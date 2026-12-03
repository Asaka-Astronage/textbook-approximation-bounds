# Error bounds for classical approximations

The three notes cover a single-exponential approximation to spherical diffusion, residence-time distributions for tanks and axial dispersion, and the van Krevelen–Hoftijzer approximation. Each table distinguishes analytic arguments, finite certificates, numerical evidence and the scope of the Lean files.

[Manuscripts and verification](WORKING-NOTES.md)

For the Lean checks, prepare the included project with `(cd mathlib-project && lake update && lake exe cache get)`, then run the relevant topic’s `check.sh`. For a prebuilt environment, set the corresponding `LDF_MATHLIB_PROJECT`, `RTD_MATHLIB_PROJECT` or `VKH_MATHLIB_PROJECT` to its absolute path.
