# c2cert — independent certificate for the error radius r > 1.3602

Rust + FLINT 3 (Arb `acb`) through FFI, 160-bit ball arithmetic.
It applies the argument principle on circles |q| = R, using 16 explicit terms plus a rigorous tail bound.

- Winding number of 1 − Σ₁: 1 on R = 0.46, 0.5 and 0.5405, so the only zero is q₁.
- Winding number of D_q: 0 on R ≤ 0.5405.
- Control circle R = 0.5415: the real zero of D_q near 0.5410 is detected, so the method does find zeros.

Since R = 0.5405 corresponds to r = R^{-1/2} > 1.3602, this re-derives the paper's radius independently of the original certificate.
The reachable ceiling of the method is r ≈ 1.35970.

Requires FLINT ≥ 3 (`brew install flint`). Run with `cargo run --release`.
Expected output: `output.txt`.
