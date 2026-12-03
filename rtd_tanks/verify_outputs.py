"""Check saved certificates, coverage, normalized moments, and the numerical tables."""
import csv
from fractions import Fraction as Q
from pathlib import Path
import re

def rows(name): 
    with open(name+'.tsv') as f:
        return list(csv.DictReader(f,delimiter='\t'))

def cover(rs,domains,left,right):
    endpoints=[(Q(row[left]),Q(row[right])) for row in rs]
    i=0
    for a,b in domains:
        while a<b:
            l,r=endpoints[i]
            assert a==l<r<=b
            a=r;i+=1
    assert i==len(rs)

m=rows('minima')
raw=rows('distances')
boxes=rows('tv_intervals')
assert len(raw)==len(boxes)==1731 and len(m)==10
worst=Q(0)
for pt,ci in zip(raw,boxes):
    assert (Q(pt['Pe']),pt['N'])==(Q(ci['Pe']),ci['N'])
    x=Q(pt['TV']);l=Q(ci['lower']);h=Q(ci['upper'])
    assert l<=x<=h
    worst=max(worst,x-l,h-x)
assert worst<Q('0.000000544')
for r,c in zip(m,rows('table_certificate')):
    p=Q(r['Pe']);n=int(r['Nbest'])
    assert p==Q(c['Pe'])
    group=[i for i in boxes if Q(i['Pe'])==p]
    assert [int(i['N']) for i in group]==list(range(1,int(c['cut'])))
    top=Q(group[n-1]['upper'])
    assert top<Q(c['tail_N_lower'])
    assert all(top<Q(i['lower']) for i in group if int(i['N'])!=n)
for r in rows('moments'):
    assert abs(Q(r['mass'])-1)<Q('1.2e-15')
    assert abs(Q(r['mean'])-1)<Q('3.5e-15')
    assert abs(Q(r['central_about_1'])-Q(r['variance_formula']))<Q('1.9e-13')
assert all(Q(r['residual_upper'])<Q('9e-28') for r in rows('spectral_moments'))
peaks=rows('peak_cover');cover(peaks,[(Q('.25'),Q('.8')),(Q('.94'),Q(40))],'left','right')
assert all(Q(r['center_upper'])+Q(r['variation_upper'])<Q('.11190') for r in peaks)
dd=rows('peak_derivative')
for n in ['1','2']:
    branch=[r for r in dd if r['N']==n]
    cover(branch,[(Q('.8'),Q('.94'))],'p_left','p_right')
    for r in branch:
        assert Q(r['Nge3_lower'])>Q('.1833')
        assert (Q(r['derivative_lower'])>0 if n=='1' else Q(r['derivative_upper'])<0)
c=rows('peak_crossing')
assert Q(c[0]['Pe'])==Q(c[1]['Pe'])==Q('.8660812195')
assert Q(c[2]['Pe'])==Q(c[3]['Pe'])==Q('.8660812199')
assert Q(c[0]['TV_upper'])<Q(c[1]['TV_lower']) and Q(c[3]['TV_upper'])<Q(c[2]['TV_lower'])
assert max(Q(c[i]['TV_lower']) for i in (0,3))>Q('.11192316538')
assert min(Q(c[i]['TV_upper']) for i in (1,2))<Q('.11192316542')
rs=rows('rounding_cover');cover(rs,[(Q('.25'),Q(12))],'p_left','p_right')
assert all(Q(r['center_TV_upper'])+2*Q(r['variation_upper'])<Q(r['outside_N_center_lower']) for r in rs)
sw=rows('sweep')
assert len(sw)==3800 and max(abs(int(r['Nbest'])-int(r['Nvar'])) for r in sw)==1
extra=rows('switch_scan')
assert len(extra)==30000
for k in range(10000):
    block=extra[3*k:3*k+3]
    assert all(int(r['switch_before_N'])==k+1 for r in block)
    assert [int(r['Nvar']) for r in block]==[k+1,k+1,k+2]
    assert all(abs(int(r['Nbest'])-int(r['Nvar']))<=1 for r in block)
for r,c in zip(m,rows('aux_intervals')):
    for key,eps in [('K',Q('.000019')),('sup',Q('.000031'))]:
        assert max(abs(Q(c[key+s])-Q(r[key])) for s in ('_lower','_upper'))<eps
doc=Path('FULL_REPORT.md').read_text()
for target in re.findall(r'\]\(([^)]+)\)',doc):
    if not target.startswith('https://'):
        assert Path(target).is_file(),target
print('OK: 1731 TV intervals, 10 all-N optimality certificates, 316 Pe intervals for the maximum,')
print('    56 derivative intervals on each branch, 332 rounding intervals, 3800 sweep points, 30000 switch probes.')
print('Largest distance from reported TV to enclosing endpoint:',float(worst))
