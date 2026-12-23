# Lean files for `paper/journal/hypertrans.tex`

Lean v4.30.0 with Mathlib (the project `../with_mathlib`, whose `M3Port` libraries must be built first).

    cd ../with_mathlib && lake build M3Port M3PortSeries && cd ../hypertrans && ./build_all.sh

`build.sh` runs one Lean at a time under a 3000 MB memory guard (`code/zeta_probe/tools/runcap.sh`, written for macOS).
Several files need close to that limit, so `build_all.sh` retries them. Four files (`HTW16`, `HTW20`, `HTW21`,
`HTQuasimodMain`) need about 3400 MB and are compiled with `build_w2.sh`. Coverage of the paper: `NOTES.md`.
Headline theorems: `HT.growthSeriesC_hypertranscendental` and `HT.companion_hypertranscendental` in `SF11.lean`.
