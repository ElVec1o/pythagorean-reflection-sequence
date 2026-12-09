# Frequently asked questions

**1. Have these papers been refereed?**
No. None has been peer reviewed. Treat the statements as claims with the proofs and certificates given.

**2. What is the main result?**
For the generic right-triangle reflection group, the growth series U and its relaxed companion V are meromorphic on |x| < 1 with infinitely many poles. So they are not D-finite and |x| = 1 is a natural boundary (paper2a, Main Theorem).

**3. Is the main result conditional?**
No open hypothesis remains in the current papers. The main statements on U and V (a pole at every x_m, transcendence, non-D-finiteness, natural boundary) rest on the transfer model theorem (`thm:model`) alone, through `thm:realpoles`: at every real travel pole the junction pairing reduces to a positive combination of the q-cosine half a q-step below its zero and minus its value half a q-step above, and the separation of the zeros of the q-cosine shows these have opposite signs. The assembly step of the transfer model is an unformalised hand proof. Given it, the chain is a hand proof with no floating-point or interval computation. The junction pairing theorem (`thm:RJ`), with the gate estimate proved partly by interval arithmetic, is kept as an additional result: it gives the sign of the pairing and the exact pole order, and is used for the poles at -x_m and the accumulation off the real axis. The statements on the travel resolvent do not use the transfer model or the junction pairing; some of them, such as pole density on an arc, are computer-assisted. The arc statements (`thm:arc`, `cor:arcUV`) and the case Q = -1 (`cor:Qminusone`) are proved in full only in repository notes; paper2a gives proof sketches.

**4. What is computer-assisted?**
Nothing in the main theorem's chain for U and V, apart from Lean proofs (and, for the Mahler part, a verified interval bound). Among other items: interval certificates for positivity of the pairing at the first twelve travel poles; the gate estimate (interval arithmetic on tau <= 5e-3, and checks at 120-digit precision, without interval arithmetic, at the six poles above it); both are used only for the sign of the pairing, the exact pole order and the poles at -x_m and off the real axis; the arc results on pole density; depth-32 universality (exact modular and rational arithmetic).

**5. What is formalised in Lean, and what is not?**
Parts only. For the main theorem: the word-length identity and faithfulness of the model to the group, and the exponent bookkeeping of the q-series identities. Not formalised: the block decomposition (M3'), the local form and the zero-separation argument of `thm:realpoles` (hand proofs), and the final transcendence chain for U and V as a whole. The algebraic core of the closed form of the junction pairing (`thm:RJ`, an additional result) is formalised with the eigen-relations and analytic estimates as hypotheses. Some files use `native_decide` and so also trust the Lean compiler; see the README list. The depth-32 universality theorem is not a Lean theorem. A Lean statement may be weaker than the paper statement or assume part of it; some assume a cited theorem (Steinberg's formula, or the absence of normal abelian subgroups).

**6. Does the result apply to a particular triangle such as legs (1,2)?**
No. U is the series of the generic group. A given triangle agrees with it only to a finite depth; for (1,2) the first deviation is at depth 33. Non-D-finiteness of the (1,2) series is a conjecture.

**7. Is universality true at all depths?**
No. paper1 refutes this: every algebraic shape deviates at some depth.

**8. Is the length formula for translations new?**
No. The formula (l^1 norm of a flow plus twice a connection cost) goes back to Droms, Lewin and Servatius (1993, Theorem 2, stated there with a minimal spanning tree on the components of the support) and is, in the minimal-forest form used here, Theorem 2.10 of Myasnikov, Roman'kov, Ushakov and Vershik (2010), for the groups F/N'. See also Sale on the Magnus embedding. paper4 places the triangle group in that setting and handles the difference due to involutive generators. In paper4's Lean section, the upper bound is machine-checked; its identification of translations with flows is not.

**9. What else is prior art?**
Isola and Piergallini studied the generic triangle group, including that its rotation subgroup is free metabelian of rank two and that it is not finitely presented. Steinberg's formula for Coxeter growth series is classical. The differential transcendence of the Hahn-Exton q-cosine follows, in stronger form, from Adamczewski, Dreyfus and Hardouin, and the Riccati unsolvability is due to Nishioka.

**10. Is beta_2 irrational or transcendental?**
Open. beta_2 < 3/2 is proved. The lower bound counts pure-travel elements: their word length is the closed-form relaxed length (Lean, `TravelInvCTrue`), and their count has limsup rate at least 1/sqrt(q*), from the travel k-sum at k=1 and the certified value Sigma_1(q*) = 1. The upper bound uses the transfer model, whose assembly step is proved by hand and not formalised, together with Pringsheim's theorem and the positivity segment lemma of paper2.

**11. Are the poles dense on the unit circle?**
Not known in general. For U and V it is proved for pi/6 <= |arg x| <= 5pi/6 (computer-assisted; the full proof is only in repository notes), and accumulation is proved at some further points. Other parts of the circle are open. The natural boundary does not depend on this.

**12. Are U and V D-algebraic?**
Open. The pole argument does not decide it.

**13. What about higher dimensions?**
`merged_novel_paper` states that for n >= 3 the orthoscheme representation is injective for generic legs (co-null and comeagre, including algebraically independent leg ratios), so the growth series is rational. The proof uses cited theorems (Vinberg; Caprace-Fujiwara and Osin) and is not formalised as a whole. It does not decide every individual shape: there are rational tuples with distinct legs where injectivity fails, (1,2,11) is injective, and no rational tuple is certified for n >= 4. `paper_orthoscheme` describes injectivity for n >= 3 as undecided there; that is the scope of that paper, and `merged_novel_paper` goes further.

**14. Was anything stated incorrectly before?**
Yes. A coprimality lemma in `merged_novel_paper` was false without a connectivity hypothesis (two disjoint edges are a counterexample). It has been corrected, with a new set form of the lemma. The irreducibility theorem is unchanged. An earlier faithfulness argument from a nonzero determinant was withdrawn. Several Lean declarations that only restated their hypotheses have been removed; they did not formalise the corresponding paper statements. The papers record further corrections.

**15. Is the shortest-relation count a Lean theorem?**
No claim of that is made here. paper4 states which of its parts are formalised and which counts come from computation; on the special angle strata the counts are computational. The shapes covered by "only these coincidences" are those outside a proper Zariski-closed set.
