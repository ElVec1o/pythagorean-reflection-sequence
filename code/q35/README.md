# q35

Exact enumeration checks for the note "Rational growth of (G_I, {a, t^±, z}) for
eventually periodic I: a partial answer to Question 3.5 of Bodart"
(`paper/journal/lamplighter_q35.tex`), concerning C. Bodart, *On finite
extensions of lamplighter groups*, arXiv:2507.13203v2.

Rust, no dependencies. A memory guard is built in (the program aborts with exit
code 3 above 12 million stored states). Peak memory for every command below is
about 100 MB.

## Build

    cargo build --release --locked

## Subcommands

    q35 bfs    <Ispec> <n>      BFS of Cay(G_I, S') to radius n (n <= 28); compares
                                every element with the word-length theorem; exit 1 on
                                any mismatch.
    q35 series <Ispec> <N>      r_I(n), n <= N, via R = 2x T^2/(1-x-x^2) + Q;
                                Berlekamp-Massey order of the sequence mod 2^61-1.
    q35 closed <Ispec> <N>      the two closed forms of the note (I empty and
                                I = Z minus 0) against the decomposition to degree N
                                (the Ispec argument is ignored); exit 1 on mismatch.
    q35 flip   <Ispec> <N> <d>  r_I(n) - r_{I xor {d}}(n), n <= N.

`Ispec` describes the positive part of I (I = -I is implied). Parts are joined
by `+` and XORed: `empty`, `all`, `mod:P:r1,r2,..` (d mod P in the list),
`set:d1,d2,..`, `pow2`, `sq` (squares), `tm` (Thue-Morse), `fact`,
`rand:seed`.

## Checks reported in the note

Word-length theorem, radius 20, 18 sets (each line must end in
`mismatches=0 identity_ok=true`):

    Q=target/release/q35
    for I in mod:2:0 mod:2:1 mod:3:0 mod:3:1,2 set:2 set:1,3 set:2,5 set:3,4,7 \
             pow2 sq tm rand:1 rand:2 rand:3 rand:4 \
             mod:2:0+set:1 mod:3:0+set:2,4 mod:2:1+set:1,3,5; do
      $Q bfs "$I" 20 | tail -1
    done
    for I in empty all set:1; do $Q bfs "$I" 16 | tail -1; done

Closed forms to degree 46:

    $Q closed empty 46

Berlekamp-Massey orders (expected 8, 8, 13, 21, 17, 18, 16, 22, 19, 32):

    $Q series empty 50 | tail -1
    for I in all set:1 set:2 set:1,2 mod:2:1 mod:2:0 mod:3:1,2 all+set:1; do
      $Q series "$I" 60 | tail -1
    done
    $Q series mod:3:0 80 | tail -1

No recurrence of order <= 40 (prints `NOT determined` at order 41):

    for I in pow2 sq tm; do $Q series "$I" 80 | tail -1; done

Local lemma (first nonzero entry d+1 at index 2d+2):

    for d in 3 5 8; do $Q flip empty 20 $d | tail -1; done

Remark on the sign: `$Q bfs empty 4` and `$Q bfs set:1 4` print the sphere
sizes; their sums are the balls of radius 4, 66 and 68.
