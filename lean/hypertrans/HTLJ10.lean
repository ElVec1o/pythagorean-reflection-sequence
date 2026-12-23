import HTLJ9
import HTIndep

/-!
# HTLJ10: the `W`-level theorem
-/

namespace HT.LJ

open Polynomial HT

noncomputable section

lemma Cdvd_iff {R : Type*} [CommRing R] (a : R) (φ : PowerSeries R) :
    PowerSeries.C a ∣ φ ↔ ∀ n, a ∣ PowerSeries.coeff n φ := by
  classical
  constructor
  · rintro ⟨c, rfl⟩ n
    rw [PowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    choose c hc using h
    refine ⟨PowerSeries.mk c, ?_⟩
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hc n]

variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]

theorem lj_W (pl : Pl W) (p : ℕ) (hp : p.Prime) (hπ : pl.π = (p : W))
    {ι : Type*} [DecidableEq ι] (j : ℕ) (x u : ι → W) (w : ι → ℕ)
    (hx : ∀ l, x l = pl.π ^ w l * u l) (hw1 : ∀ l, 1 ≤ w l) (hu : ∀ l, u l ≠ 0)
    (hdist : ∀ i k, i ≠ k → w i = w k → u i ^ p ≠ u k ^ p)
    (hper : ∀ M, ∃ T, 0 < T ∧ p ^ M ∣ T ∧ ∀ i, pl.π ^ M ∣ u i ^ T - 1)
    (hroots : ∀ N, ¬ p ∣ N → 1 ≤ N → ∃ Z : Finset W, Z.card = Nat.totient N ∧
      (∀ z ∈ Z, z ^ N = 1 ∧ ∀ m, ¬ N ∣ m → IsUnit (1 - z ^ m)) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → IsUnit (a - b))
    (hNu : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : W)) :
    DiffIndep (fun l => HT.UN.lambertJ j (x l)) := by
  classical
  set f : ι → PowerSeries W := fun l => HT.UN.lambertJ j (x l) with hf
  by_contra hcon
  unfold DiffIndep at hcon
  push Not at hcon
  have hex : ∃ d, ∃ P : MvPolynomial (ι × ℕ) W[X], P ≠ 0 ∧ evalADEs f P = 0 ∧ P.totalDegree = d := by
    obtain ⟨P, h0, h1⟩ := hcon
    exact ⟨_, P, h0, h1, rfl⟩
  obtain ⟨P, hP0, hPf, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ S : MvPolynomial (ι × ℕ) W[X], S ≠ 0 → S.totalDegree < P.totalDegree →
      evalADEs f S ≠ 0 := by
    intro S hS0 hSd hSf
    rw [hPd] at hSd
    exact Nat.find_min hex hSd ⟨S, hS0, hSf, rfl⟩
  have hvars : P.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    obtain ⟨p, rfl⟩ : ∃ p, P = MvPolynomial.C p := by
      have := MvPolynomial.vars_eq_empty_iff_eq_C.1 h
      exact ⟨_, this⟩
    simp only [evalADEs, MvPolynomial.eval₂_C] at hPf
    have : p = 0 := Polynomial.coe_injective W (by simpa using hPf)
    exact hP0 (by rw [this, map_zero])
  set I0 : Finset ι := P.vars.image Prod.fst with hI0
  have hI0ne : I0.Nonempty := hvars.image _
  obtain ⟨i1, hi1, hmin1⟩ := Finset.exists_min_image I0 w hI0ne
  set wB := w i1 with hwB
  set B : Finset ι := I0.filter (fun l => w l = wB) with hBdef
  have hi1B : i1 ∈ B := Finset.mem_filter.2 ⟨hi1, rfl⟩
  have hBI : ∀ l ∈ B, l ∈ I0 := fun l hl => (Finset.mem_filter.1 hl).1
  have hBI' : ∀ l ∈ B, l ∈ P.vars.image Prod.fst := hBI
  have hBw : ∀ l ∈ B, w l = wB := fun l hl => (Finset.mem_filter.1 hl).2
  have hVne : (P.vars.filter fun q => q.1 ∈ B).Nonempty := by
    obtain ⟨q, hq, hq2⟩ := Finset.mem_image.1 hi1
    exact ⟨q, Finset.mem_filter.2 ⟨hq, hq2 ▸ hi1B⟩⟩
  obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image _ Prod.snd hVne
  obtain ⟨hp0v, hp0B⟩ := Finset.mem_filter.1 hp0
  set Dm := p0.2 with hDm
  have hD : ∀ q ∈ P.vars, q.1 ∈ B → q.2 ≤ Dm := fun q hq hqB =>
    hmax q (Finset.mem_filter.2 ⟨hq, hqB⟩)
  have hmin' : ∀ q ∈ P.vars, wB ≤ w q.1 := fun q hq => hmin1 _ (Finset.mem_image_of_mem _ hq)
  have hI' : ∀ q ∈ P.vars, q.1 ∉ B → wB + 1 ≤ w q.1 := by
    intro q hq hqB
    have h1 := hmin' q hq
    have h2 : w q.1 ≠ wB := fun h => hqB (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hq, h⟩)
    omega
  -- the separants
  have hSf : ∀ S : MvPolynomial (ι × ℕ) W[X], S = MvPolynomial.pderiv p0 P → evalADEs f S ≠ 0 := by
    rintro S rfl
    exact hmin _ (pderiv_ne_zero_gen hp0v) (totalDegree_pderiv_lt_gen hp0v)
  set F' : ι → PowerSeries W := fun l => if l ∈ I0 then f l else 0 with hF'
  have hrep : ∀ R : MvPolynomial (ι × ℕ) W[X], (∀ q ∈ R.vars, q.1 ∈ I0) →
      evalADEs F' R = evalADEs f R := by
    intro R hR
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i t hi ht
    beta_reduce
    have hi' := hR i ((MvPolynomial.mem_vars_iff_mem_support i).2
      ⟨t, MvPolynomial.mem_support_iff.2 ht, hi⟩)
    simp only [hF', if_pos hi']
  have hSvarsP : ∀ i, ∀ q ∈ (MvPolynomial.pderiv (i, Dm) P).vars, q ∈ P.vars := by
    intro i q hq
    obtain ⟨d, hd, hdq⟩ := (MvPolynomial.mem_vars_iff_mem_support q).1 hq
    refine (MvPolynomial.mem_vars_iff_mem_support q).2 ⟨d + Finsupp.single (i, Dm) 1, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff] at hd ⊢
      rw [coeff_pderiv_gen] at hd
      exact left_ne_zero_of_mul hd
    · rw [Finsupp.mem_support_iff] at hdq ⊢
      rw [Finsupp.add_apply]; omega
  set g : ι → PowerSeries W := fun i => evalADEs F' (MvPolynomial.pderiv (i, Dm) P) with hg
  have hg0 : g p0.1 ≠ 0 := by
    simp only [hg]
    rw [hrep _ (fun q hq => Finset.mem_image_of_mem _ (hSvarsP _ q hq))]
    exact hSf _ rfl
  obtain ⟨n, hn⟩ : ∃ n, ¬ ∀ i ∈ B, PowerSeries.C (pl.π ^ n) ∣ g i := by
    obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k (g p0.1) ≠ 0 := by
      by_contra h
      push Not at h
      exact hg0 (PowerSeries.ext fun k => by simpa using h k)
    obtain ⟨n, hn⟩ : ∃ n, ¬ pl.π ^ n ∣ PowerSeries.coeff k (g p0.1) := by
      by_contra h
      push Not at h
      exact hk (pl.hsep _ h)
    exact ⟨n, fun h => hn ((Cdvd_iff _ _).1 (h p0.1 hp0B) k)⟩
  set asc : W := (((1 : ℕ).ascFactorial Dm : ℕ) : W) with hascdef
  have hasc : asc ≠ 0 := Nat.cast_ne_zero.2 (Nat.ascFactorial_pos 0 Dm).ne'
  have hdistB : ∀ i ∈ B, ∀ k ∈ B, i ≠ k → u i ^ p ≠ u k ^ p := fun i hi k hk hik =>
    hdist i k hik (by rw [hBw i hi, hBw k hk])
  obtain ⟨δ, hδ⟩ := coeff_bound pl p hp hπ B u (fun i _ => hu i) hdistB
    (fun M => by obtain ⟨T, h1, h2, h3⟩ := hper M; exact ⟨T, h1, h2, fun i _ => h3 i⟩) hroots j asc hasc
  set M : ℕ := n + δ + 1 with hM
  set Q : W[X] := Qden W M with hQ
  set T0 : ι → PowerSeries W := fun l => if l ∈ I0 then trunc j (x l) M else 0 with hT0def
  have hT0 : ∀ l, RatQ Q (T0 l) := fun l => by
    by_cases hl : l ∈ I0
    · simp only [hT0def, if_pos hl]; exact trunc_ratQ j (x l) M
    · simp only [hT0def, if_neg hl]; simpa using RatQ.poly Q 0
  have hrat : ∀ i, RatQ Q (evalADEs T0 (MvPolynomial.pderiv (i, Dm) P)) := fun i =>
    ratQ_evalADEs Q T0 hT0 _
  choose e0 he0 using fun i => (hrat i).mono
  set e : ℕ := B.sup e0 with he
  have hPex : ∀ i, ∃ Pn : W[X], i ∈ B → (Q : PowerSeries W) ^ e *
      evalADEs T0 (MvPolynomial.pderiv (i, Dm) P) = Pn := by
    intro i
    by_cases hi : i ∈ B
    · obtain ⟨Pn, h⟩ := he0 i e (Finset.le_sup hi)
      exact ⟨Pn, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Pn hPn using hPex
  have hloc : ∀ N : ℕ, M ≤ N → ¬ p ∣ N → ∀ ζ : W, ζ ^ N = 1 → (∀ m, ¬ N ∣ m → IsUnit (1 - ζ ^ m)) →
      pl.π ^ M ∣ asc * ∑ i ∈ B, (Pn i).eval ζ * (u i ^ N * (N : W) ^ j) := by
    intro N hMN hNp ζ hζ hcu
    exact local_ineq pl j x u w hx hw1 P hPf B wB (hw1 i1) hBw hBI' hI' hmin' Dm hD M e Pn hPn N hMN
      (by omega) ζ hζ (hNu N hNp) hcu
  have hcoef := hδ M Pn hloc
  have hMδ : M - δ = n + 1 := by omega
  apply hn
  intro i hi
  have h1 : PowerSeries.C (pl.π ^ n) ∣ (Pn i : PowerSeries W) := (Cdvd_iff _ _).2 fun t => by
    rw [Polynomial.coeff_coe]
    have := hcoef i hi t
    rw [hMδ] at this
    exact (pow_dvd_pow pl.π (by omega)).trans this
  have hdiv : ∀ l, PowerSeries.C (pl.π ^ M) ∣ F' l - T0 l := by
    intro l
    by_cases hl : l ∈ I0
    · simp only [hF', hT0def, if_pos hl, hf]
      refine (_root_.map_dvd PowerSeries.C ?_).trans (lambertJ_sub_trunc j (x l) M)
      rw [hx l, mul_pow, ← pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow _ (by nlinarith [hw1 l])) _
    · simp [hF', hT0def, hl]
  have h2 := evalADEs_congr hdiv (MvPolynomial.pderiv (i, Dm) P)
  have hQc : PowerSeries.constantCoeff (Q : PowerSeries W) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact Qden_coeff_zero M
  have hu1 : IsUnit ((Q : PowerSeries W) ^ e) :=
    (PowerSeries.isUnit_iff_constantCoeff).2 (by rw [map_pow, hQc, one_pow]; exact isUnit_one)
  have h3 : PowerSeries.C (pl.π ^ n) ∣ (Q : PowerSeries W) ^ e * g i := by
    have : (Q : PowerSeries W) ^ e * g i = (Pn i : PowerSeries W) +
        (Q : PowerSeries W) ^ e * (evalADEs F' (MvPolynomial.pderiv (i, Dm) P) -
          evalADEs T0 (MvPolynomial.pderiv (i, Dm) P)) := by
      rw [← hPn i hi]; simp only [hg]; ring
    rw [this]
    exact dvd_add h1 (Dvd.dvd.mul_left ((_root_.map_dvd PowerSeries.C (pow_dvd_pow pl.π (by omega))).trans h2) _)
  exact (hu1.dvd_mul_left).1 h3

end

end HT.LJ

#print axioms HT.LJ.lj_W
