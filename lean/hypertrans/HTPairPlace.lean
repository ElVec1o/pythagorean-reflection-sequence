import HTPairRes
import HTIndepTransfer

/-!
# `2H_0(q^k)` and `2q^k H_1(q^k)`, `k` odd, are differentially independent

The points are the Teichmuller lifts `e` of primitive roots of unity of order `l (2t+3)`, `l` an odd common multiple
of the exponents `k ≤ m`.  At `c = e²` the series at `c^k` has a pole of size `n_k`, `2 n_k + 1 = l (2t+3) / k`,
and `(c^k)^{n_k+1} = e^k`.
-/

namespace HT

open Filter

noncomputable section

/-- The odd positive integers. -/
abbrev Od := {k : ℕ // Odd k}

lemma Od.ne (k : Od) : k.1 ≠ 0 := k.2.pos.ne'

/-- `f(q^k)`. -/
abbrev xpow {R : Type*} [CommRing R] (k : Od) (f : PowerSeries R) : PowerSeries R := PowerSeries.expand k.1 k.ne f

/-- `2H_0` and `2q H_1`. -/
def sec (𝓕 : Forms) (𝓖 : OddForms) (R : Type) [CommRing R] : Bool → PowerSeries R
  | false => PhiS 𝓕 R
  | true => PsiS 𝓕 𝓖 R

lemma map_sec (𝓕 : Forms) (𝓖 : OddForms) {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (b : Bool) :
    PowerSeries.map i (sec 𝓕 𝓖 R b) = sec 𝓕 𝓖 S b := by
  cases b
  · exact map_PhiS 𝓕 i
  · exact map_PsiS 𝓕 𝓖 i

lemma exists_multiple (m : ℕ) : ∃ l : ℕ, Odd l ∧ ∀ k : ℕ, Odd k → k ≤ m → k ∣ l := by
  classical
  refine ⟨∏ k ∈ (Finset.range (m + 1)).filter fun k => Odd k, k, ?_, fun k hk hkm => ?_⟩
  · exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun k hk => (Finset.mem_filter.1 hk).2
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk⟩)

section Points
variable (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]

local notation "𝕎" => WittVector 2 k

/-- The points. -/
theorem exists_points (l : ℕ) (hl : Odd l) : ∃ e : ℕ → 𝕎, (∀ t, IsUnit (e t)) ∧
    (∀ i j, i ≠ j → IsUnit (e i - e j)) ∧
    ∀ d a : ℕ, l = d * a → ∃ B : RootPlace 𝕎 𝕎, B.π = 2 ∧ (∀ t, B.N t = a * (2 * t + 3)) ∧
      (∀ t, B.c t = (e t ^ 2) ^ d) ∧ ∀ t, e t ^ (d * B.N t) = 1 := by
  have hirr : Irreducible ((2 : ℕ) : 𝕎) := WittVector.irreducible 2
  have hroot : ∀ t : ℕ, ∃ ξ : k, IsPrimitiveRoot ξ (l * (2 * t + 3)) := fun t => by
    have : NeZero ((l * (2 * t + 3) : ℕ) : k) := ⟨by
      rw [Ne, CharP.cast_eq_zero_iff k 2]
      have h1 : Odd (l * (2 * t + 3)) := hl.mul ⟨t + 1, by ring⟩
      exact h1.not_two_dvd_nat⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot k _
  choose ξ hξ using hroot
  let e : ℕ → 𝕎 := fun t => WittVector.teichmuller 2 (ξ t)
  have he0 : ∀ t, WittVector.constantCoeff (e t) = ξ t := fun t => WittVector.teichmuller_coeff_zero 2 (ξ t)
  have he1 : ∀ t, e t ^ (l * (2 * t + 3)) = 1 := fun t => by
    change WittVector.teichmuller 2 (ξ t) ^ _ = 1
    rw [← map_pow, (hξ t).pow_eq_one, map_one]
  have hunit : ∀ x : 𝕎, WittVector.constantCoeff x ≠ 0 → IsUnit x := fun x hx =>
    WittVector.isUnit_of_coeff_zero_ne_zero x hx
  have hpos : ∀ t, 0 < l * (2 * t + 3) := fun t => Nat.mul_pos hl.pos (by omega)
  refine ⟨e, fun t => ?_, fun i j hij => ?_, ?_⟩
  · refine IsUnit.of_mul_eq_one (e t ^ (l * (2 * t + 3) - 1)) ?_
    rw [← pow_succ', Nat.sub_add_cancel (hpos t), he1]
  · apply hunit
    rw [map_sub, he0, he0, sub_ne_zero]
    intro h
    apply hij
    have h1 : l * (2 * i + 3) = l * (2 * j + 3) := by rw [(hξ i).eq_orderOf, (hξ j).eq_orderOf, h]
    have := Nat.eq_of_mul_eq_mul_left hl.pos h1
    omega
  · intro d a hda
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hda; exact hl.pos.ne' hda
    have ha : Odd a := (Nat.odd_mul.1 (hda ▸ hl)).2
    have ha1 := ha.pos
    let N : ℕ → ℕ := fun t => a * (2 * t + 3)
    have hNodd : ∀ t, Odd (N t) := fun t => ha.mul ⟨t + 1, by ring⟩
    have hdN : ∀ t, d * N t = l * (2 * t + 3) := fun t => by simp only [N]; rw [hda]; ring
    have hdvd : ∀ t j, ((ξ t ^ 2) ^ d) ^ j = 1 → N t ∣ j := by
      intro t j h
      rw [← pow_mul, ← pow_mul] at h
      have h1 := (hξ t).dvd_of_pow_eq_one _ h
      rw [← hdN, show 2 * (d * j) = d * (2 * j) by ring] at h1
      have h2 := Nat.dvd_of_mul_dvd_mul_left hd h1
      exact (Nat.Coprime.dvd_mul_left ((hNodd t).coprime_two_right)).1 h2
    have hpow : ∀ t, ((ξ t ^ 2) ^ d) ^ N t = 1 := fun t => by
      rw [← pow_mul, hdN, ← pow_mul, mul_comm 2, pow_mul, (hξ t).pow_eq_one, one_pow]
    let c : ℕ → 𝕎 := fun t => (e t ^ 2) ^ d
    have hc0 : ∀ t, WittVector.constantCoeff (c t) = (ξ t ^ 2) ^ d := fun t => by
      simp only [c, map_pow, he0]
    refine ⟨RootPlace.ofDVR ((2 : ℕ) : 𝕎) hirr N c (fun t => ?_) hNodd (fun t => ?_)
      (fun t => witt_isUnit_natCast 2 k (hNodd t).not_two_dvd_nat) (fun t j h => ?_) (fun i j hij => ?_),
      Nat.cast_ofNat, fun _ => rfl, fun _ => rfl, fun t => ?_⟩
    · simp only [N]; nlinarith
    · simp only [c]
      rw [← pow_mul, hdN, ← pow_mul, mul_comm 2, pow_mul, he1, one_pow]
    · apply hunit
      rw [map_sub, map_one, map_pow, hc0, sub_ne_zero]
      exact fun h' => h (hdvd t j h'.symm)
    · apply hunit
      rw [map_sub, hc0, hc0, sub_ne_zero]
      intro h
      have h1 : N i ∣ N j := hdvd i _ (by rw [h]; exact hpow j)
      have h2 : N j ∣ N i := hdvd j _ (by rw [← h]; exact hpow i)
      have h3 := Nat.dvd_antisymm h1 h2
      simp only [N] at h3
      have := Nat.eq_of_mul_eq_mul_left ha1 h3
      omega
    · change e t ^ (d * N t) = 1
      rw [hdN, he1]

end Points

/-- Over the Witt vectors. -/
theorem sec_indep_witt (𝓕 : Forms) (𝓖 : OddForms) (hκ : 𝓖.κ = 𝓕.κ) (k : Type) [Field k] [CharP k 2]
    [IsAlgClosed k] (m : ℕ) :
    DiffIndep fun p : Bool × {d : Od // d.1 ≤ m} => xpow p.2.1 (sec 𝓕 𝓖 (WittVector 2 k) p.1) := by
  have : CharZero (WittVector 2 k) := witt_charZero 2 k
  obtain ⟨l, hl, hlm⟩ := exists_multiple m
  obtain ⟨e, heu, hed, hpl⟩ := exists_points k l hl
  choose q hq using fun d : {d : Od // d.1 ≤ m} => hlm d.1.1 d.1.2 d.2
  choose B hBπ hBN hBc hBe using fun d : {d : Od // d.1 ≤ m} => hpl d.1.1 (q d) (hq d)
  have hq1 : ∀ d, 1 ≤ q d := fun d => Nat.pos_of_ne_zero fun h => by
    have := hq d; rw [h, mul_zero] at this; exact hl.pos.ne' this
  have hqlt : ∀ d d' : {d : Od // d.1 ≤ m}, d' < d → q d + 1 ≤ q d' := by
    intro d d' h
    have h1 : d'.1.1 < d.1.1 := h
    by_contra hcon
    have h2 : q d' ≤ q d := by omega
    have h3 : d'.1.1 * q d' < d.1.1 * q d :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) (Nat.mul_lt_mul_of_pos_right h1 (hq1 d))
    rw [← hq, ← hq] at h3
    exact lt_irrefl _ h3
  choose n hn using fun (d : {d : Od // d.1 ≤ m}) (t : ℕ) => (B d).hodd t
  have hn1 : ∀ d t, t + 1 ≤ n d t := by
    intro d t
    have h1 := hn d t
    rw [hBN] at h1
    have : 1 * (2 * t + 3) ≤ q d * (2 * t + 3) := Nat.mul_le_mul_right _ (hq1 d)
    omega
  have hn2 : ∀ d d', d' < d → ∀ t, n d t + (t + 1) ≤ n d' t := by
    intro d d' h t
    have h1 := hn d t
    have h2 := hn d' t
    rw [hBN] at h1 h2
    have : (q d + 1) * (2 * t + 3) ≤ q d' * (2 * t + 3) := Nat.mul_le_mul_right _ (hqlt d d' h)
    rw [add_mul, one_mul] at this
    omega
  -- the residues
  have H : ∀ d t, ∃ r₀ r₁ : WittVector 2 k, IsUnit r₀ ∧ 2 ∣ r₁ - e t ^ d.1.1 * r₀ ∧
      PoleAt (2 ^ (2 * n d t)) (e t ^ 2) (2 ^ n d t * r₀) (xpow d.1 (sec 𝓕 𝓖 (WittVector 2 k) false)) ∧
      PoleAt (2 ^ (2 * n d t)) (e t ^ 2) (2 ^ n d t * r₁) (xpow d.1 (sec 𝓕 𝓖 (WittVector 2 k) true)) := by
    intro d t
    obtain ⟨r₀, r₁, h0, h1, h2, h3⟩ := pair_residues 𝓕 𝓖 hκ (B d) (hBπ d) t (n d t) (hn d t)
    have hξ : (B d).c t ^ (n d t + 1) = e t ^ d.1.1 := by
      rw [hBc, ← pow_mul, ← pow_mul,
        show 2 * (d.1.1 * (n d t + 1)) = d.1.1 * (B d).N t + d.1.1 by rw [hn d t]; ring, pow_add, hBe, one_mul]
    rw [hξ] at h1
    rw [hBc] at h2 h3
    have hku : IsUnit ((d.1.1 : ℕ) : WittVector 2 k) := witt_isUnit_natCast 2 k d.1.2.not_two_dvd_nat
    obtain ⟨y, hy⟩ := (hku.mul (((heu t).pow 2).pow (d.1.1 - 1))).exists_right_inv
    refine ⟨r₀ * y, r₁ * y, h0.mul (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hy)), ?_, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := h1
      exact ⟨w * y, by linear_combination y * hw⟩
    · rw [← mul_assoc (2 ^ n d t) r₀ y]
      exact h2.expand d.1.ne ((heu t).pow 2) hy
    · rw [← mul_assoc (2 ^ n d t) r₁ y]
      exact h3.expand d.1.ne ((heu t).pow 2) hy
  -- a place, for `π` and `v`
  obtain ⟨B₀, hB₀, -⟩ := hpl l 1 (by rw [mul_one])
  refine indep_pairs B₀ (fun d : {d : Od // d.1 ≤ m} => d.1.1) (fun d => d.1.2) _ e
    (fun i j h => AddValuation.eq_zero_of_isUnit B₀.v B₀.hv (hed i j h))
    (fun d t => n d t + (t + 1)) n (fun d t => ?_) (fun d => ?_) ?_ ?_
  · have := hn1 d t
    beta_reduce; omega
  · refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    simp only [id]; omega
  · intro d d' h i t
    rw [hB₀]
    obtain ⟨r₀, r₁, -, -, h2, h3⟩ := H d' t
    have h4 := hn2 d d' h t
    have h5 : ∀ x : WittVector 2 k, 2 ^ (n d t + (t + 1)) ∣ 2 ^ n d' t * x := fun x =>
      (pow_dvd_pow 2 h4).mul_right x
    have h6 : (2 : WittVector 2 k) ^ (n d t + (t + 1)) ∣ 2 ^ (2 * n d' t) := pow_dvd_pow 2 (by omega)
    cases i
    · exact (h2.mono h6).regAt (h5 _)
    · exact (h3.mono h6).regAt (h5 _)
  · intro d t
    rw [hB₀]
    obtain ⟨r₀, r₁, h0, h1, h2, h3⟩ := H d t
    have h6 : (2 : WittVector 2 k) ^ (n d t + (t + 1)) ∣ 2 ^ (2 * n d t) :=
      pow_dvd_pow 2 (by have := hn1 d t; omega)
    exact ⟨r₀, r₁, h0, h1, h2.mono h6, h3.mono h6⟩

/-- **The two sections**, over every field of characteristic 0. -/
theorem sec_indep (𝓕 : Forms) (𝓖 : OddForms) (hκ : 𝓖.κ = 𝓕.κ) {L : Type} [Field L] [CharZero L] (m : ℕ) :
    DiffIndep fun p : Bool × {d : Od // d.1 ≤ m} => xpow p.2.1 (sec 𝓕 𝓖 L p.1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k := AlgebraicClosure (ZMod 2)
  let W := WittVector 2 k
  have : CharZero W := witt_charZero 2 k
  have : CharZero (FractionRing W) := charZero_of_injective_algebraMap
    (IsFractionRing.injective W (FractionRing W))
  have h3 := DiffIndep.transfer (O := W) (K := FractionRing W) (F := ℚ) (L := L)
    (f := fun p : Bool × {d : Od // d.1 ≤ m} => xpow p.2.1 (sec 𝓕 𝓖 W p.1))
    (f₀ := fun p => xpow p.2.1 (sec 𝓕 𝓖 ℚ p.1))
    (fun p => by rw [PowerSeries.map_expand, PowerSeries.map_expand, map_sec, map_sec])
    (sec_indep_witt 𝓕 𝓖 hκ k m)
  simp only [PowerSeries.map_expand, map_sec] at h3
  exact h3

end

end HT
#print axioms HT.sec_indep
