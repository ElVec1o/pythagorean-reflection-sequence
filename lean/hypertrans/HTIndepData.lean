import HTIndep
import HTProd

/-!
# The data of Theorem 2.10 for `1/P_a` and `L_a` at a root place

The proof of Proposition 3.1 with `D = 1`, `k₁ = N`, `k₂ = 2N`, keeping the expansion instead of applying Theorem A'.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

/-- At every point `c t`: `f` has an expansion modulo valuation `2 e N`, with a pole of order `1`, whose
coefficient has valuation `e N`. -/
def PlaceData (B : RootPlace O V) (e : ℕ) (f : PowerSeries O) : Prop :=
  ∃ a : ℕ → ℤ → V, (∀ t, ExpandsMod B.π B.v B.hv f (B.c t) (a t) ((e * (2 * B.N t) : ℕ) : ℝ)) ∧
    (∀ t, ∀ j : ℕ, 1 < j → (((e * (2 * B.N t) : ℕ) : ℝ) : WithTop ℝ) ≤ B.v (a t (-(j : ℤ)))) ∧
    (∀ t, B.v (a t (-((1 : ℕ) : ℤ))) = (((e * B.N t : ℕ) : ℝ) : WithTop ℝ)) ∧
    ∀ t, ∀ j : ℕ, 1 ≤ j → (((e * B.N t : ℕ) : ℝ) : WithTop ℝ) ≤ B.v (a t (-(j : ℤ)))

theorem propB_data [IsDomain O] [CharZero O] (B : RootPlace O V)
    (l u : O) (e : ℕ) (hu : IsUnit u) (he : 1 ≤ e) (hl : l = u * B.π ^ e)
    (r : ℕ → PowerSeries O) (f : PowerSeries O)
    (hf : ∀ L, PowerSeries.C (l ^ L) ∣ f - ∑ k ∈ Finset.range L, PowerSeries.C (l ^ k) * r k)
    (ha : ∀ i, ∀ k < B.N i, ∃ g, Pol (algebraMap O V) (B.c i) 0 (r k) g)
    (hb : ∀ i k, B.N i ≤ k → k < 2 * B.N i → ∃ g, Pol (algebraMap O V) (B.c i) 1 (r k) g ∧
      (k = B.N i → ∃ j < 1, IsUnit (PowerSeries.coeff j g))) : PlaceData B e f := by
  have h12 : ∀ i, B.N i < 2 * B.N i := fun i => by have := B.hN i; omega
  classical
  obtain ⟨π, hsep, v, hv, hunit, hπ, hred, N, c, hN, hodd, hc, hNu, hcu, hdist⟩ := B
  simp only at hl ha hb h12
  unfold PlaceData
  simp only
  have hvl : ∀ k : ℕ, v (algebraMap O V (l ^ k)) = ((e * k : ℕ) : ℝ) := by
    intro k
    rw [hl, mul_pow, ← pow_mul, map_mul, v.map_mul, v_natPow π v hπ,
      AddValuation.eq_zero_of_isUnit v hv ((hu.pow k).map _), zero_add]
  have H : ∀ i k, ∃ y : V⸨X⸩, k < (2 * N i) → Rel (algebraMap O V) (c i) (r k) y ∧
      (k < N i → ∀ j : ℕ, 1 ≤ j → y.coeff (-(j : ℤ)) = 0) ∧
      (∀ j : ℕ, 1 < j → y.coeff (-(j : ℤ)) = 0) ∧
      (k = N i → ∃ j : ℕ, 1 ≤ j ∧ IsUnit (y.coeff (-(j : ℤ)))) := by
    intro i k
    rcases lt_or_ge k (N i) with h | h
    · obtain ⟨g, hg⟩ := ha i k h
      refine ⟨_, fun _ => ⟨hg, fun _ j hj => ?_, fun j hj => ?_, fun h' => by omega⟩⟩ <;>
      · rw [Pol.coeff, if_neg (by omega)]
    · by_cases h2 : k < (2 * N i)
      · obtain ⟨g, hg, hg2⟩ := hb i k h h2
        refine ⟨_, fun _ => ⟨hg, fun h' => by omega, fun j hj => ?_, fun h' => ?_⟩⟩
        · rw [Pol.coeff, if_neg (by omega)]
        · obtain ⟨j, hj, hju⟩ := hg2 h'
          refine ⟨1 - j, by omega, ?_⟩
          rwa [Pol.coeff, if_pos (by omega), show 1 - (1 - j) = j by omega]
      · exact ⟨0, fun h' => absurd h' h2⟩
  choose y hy using H
  set Y : ℕ → V⸨X⸩ := fun i => ∑ k ∈ Finset.range ((2 * N i)),
    HahnSeries.C (algebraMap O V (l ^ k)) * y i k with hYdef
  have hYc : ∀ i (n : ℤ), (Y i).coeff n = ∑ k ∈ Finset.range ((2 * N i)),
      algebraMap O V (l ^ k) * (y i k).coeff n := by
    intro i n
    rw [hYdef]
    rw [show ∀ F : ℕ → V⸨X⸩, (∑ j ∈ Finset.range ((2 * N i)), F j).coeff n =
      ∑ j ∈ Finset.range ((2 * N i)), (F j).coeff n from
        fun F => map_sum (HahnSeries.coeff.addMonoidHom _) F _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hYrel : ∀ i, Rel (algebraMap O V) (c i)
      (∑ k ∈ Finset.range ((2 * N i)), PowerSeries.C (l ^ k) * r k) (Y i) := fun i =>
    Rel.sum _ fun k hk => (Rel.C _).mul (hy i k (Finset.mem_range.1 hk)).1
  -- polar coefficients have valuation at least `e N`
  have hge : ∀ i, ∀ j : ℕ, 1 ≤ j → (((e * N i : ℕ) : ℝ) : WithTop ℝ) ≤ v ((Y i).coeff (-(j : ℤ))) := by
    intro i j hj
    rw [hYc]
    refine v_sum_ge v hv _ _ _ fun k hk => ?_
    rcases lt_or_ge k (N i) with h | h
    · rw [(hy i k (Finset.mem_range.1 hk)).2.1 h j hj, mul_zero, v.map_zero]; exact le_top
    · rw [v.map_mul, hvl]
      refine le_trans ?_ (le_add_of_nonneg_right (hv _))
      exact_mod_cast Nat.mul_le_mul_left e h
  have hv0 : ∀ x, IsUnit x → v x = 0 := fun x hx => AddValuation.eq_zero_of_isUnit v hv hx
  refine ⟨fun i => (Y i).coeff, ?_, ?_, ?_, hge⟩
  · intro i
    obtain ⟨d, n, hd, h1, h2⟩ := hYrel i
    refine ExpandsMod.of_exact (k := e * (2 * N i)) le_rfl n d (Y i) hd ?_ h2
    rw [← h1, ← mul_sub]
    refine Dvd.dvd.mul_left (dvd_trans (map_dvd PowerSeries.C ?_) (hf ((2 * N i)))) _
    rw [hl, mul_pow, ← pow_mul]
    exact dvd_mul_left _ _
  · intro i j hj
    beta_reduce
    rw [hYc, Finset.sum_eq_zero, v.map_zero]
    · exact le_top
    · intro k hk
      rw [(hy i k (Finset.mem_range.1 hk)).2.2.1 j hj, mul_zero]
  · intro i
    obtain ⟨j, hj, hju⟩ := (hy i (N i) (h12 i)).2.2.2 rfl
    obtain rfl : j = 1 := by
      by_contra hne
      have h0 := (hy i (N i) (h12 i)).2.2.1 j (by omega)
      rw [h0] at hju
      have h9 := hv0 _ hju
      rw [v.map_zero] at h9
      exact absurd h9 (by simp)
    refine le_antisymm ?_ (hge i 1 hj)
    by_contra hcon
    push Not at hcon
    rw [hYc, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (h12 i))] at hcon
    have h3 : (((e * N i : ℕ) : ℝ) : WithTop ℝ) < v (∑ k ∈ (Finset.range ((2 * N i))).erase (N i),
        algebraMap O V (l ^ k) * (y i k).coeff (-((1 : ℕ) : ℤ))) := by
      refine lt_of_lt_of_le ?_ (v_sum_ge v hv _ _ ((e * (N i + 1) : ℕ) : ℝ) fun k hk => ?_)
      · exact_mod_cast Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) he
      · obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hk
        rcases lt_or_ge k (N i) with h | h
        · rw [(hy i k (Finset.mem_range.1 h5)).2.1 h 1 hj, mul_zero, v.map_zero]; exact le_top
        · rw [v.map_mul, hvl]
          refine le_trans ?_ (le_add_of_nonneg_right (hv _))
          exact_mod_cast Nat.mul_le_mul_left e (by omega : N i + 1 ≤ k)
    have h6 := v.map_lt_add hcon (show _ < v (-_) by rw [v.map_neg]; exact h3)
    rw [add_neg_cancel_right, v.map_mul, hvl, AddValuation.eq_zero_of_isUnit v hv hju, add_zero] at h6
    exact lt_irrefl _ h6

theorem phi_data [IsDomain O] [CharZero O] (B : RootPlace O V) (l u : O) (e' : ℕ) (hu : IsUnit u)
    (he' : 1 ≤ e') (hl : l = u * B.π ^ e') (m : ℕ) (hm : m = 1) (e : ℕ → ℕ) (he : ∀ k, k ≤ e k) :
    PlaceData B e' (phi l m e) := by
  subst hm
  have key : ∀ i k, k < 2 * B.N i → ∃ g : PowerSeries V, IsUnit g ∧
      Pol (algebraMap O V) (B.c i) (1 * if k < B.N i then 0 else 1)
        (PowerSeries.X ^ e k * qinv O k ^ 1) g := by
    intro i k hk
    obtain ⟨g, hg, hp⟩ := B.qinv i k hk
    have h1 := (Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ e k)).mul (hp.pow 1)
    rw [zero_add, map_pow, xpandS_X, Polynomial.coe_pow, Polynomial.coe_X] at h1
    exact ⟨_, ((B.isUnit_x i).pow _).mul (hg.pow 1), h1⟩
  refine propB_data B l u e' hu he' hl _ _
    (fun L => qsum_C_dvd (fun k => (pow_dvd_pow _ (he k)).mul_right _) l L)
    ?_ ?_
  · intro i k hk
    obtain ⟨g, -, hp⟩ := key i k (by omega)
    rw [if_pos hk, mul_zero] at hp
    exact ⟨g, hp⟩
  · intro i k h1 h2
    obtain ⟨g, hg, hp⟩ := key i k h2
    rw [if_neg (by omega), mul_one] at hp
    refine ⟨g, hp, fun _ => ⟨0, one_pos, ?_⟩⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact hg.map _

theorem lambert_data [IsDomain O] [CharZero O] (B : RootPlace O V) (l u : O) (e' : ℕ)
    (hu : IsUnit u) (he' : 1 ≤ e') (hl : l = u * B.π ^ e') : PlaceData B e' (lambert l) := by
  rw [lambert_eq_qsum]
  refine propB_data B l u e' hu he' hl _ _
    (fun L => qsum_C_dvd (fun k => ?_) l L)
    ?_ ?_
  · split_ifs
    · exact dvd_zero _
    · exact dvd_mul_right _ _
  · intro i k hk
    by_cases h0 : k = 0
    · rw [if_pos h0]
      exact ⟨_, by simpa using Pol.poly (ψ := algebraMap O V) (c := B.c i) 0⟩
    · obtain ⟨g, -, hp⟩ := Pol.geom_reg (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ k) (B.hcu i k fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      have h1 := (Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ k)).mul hp
      rw [Polynomial.coe_pow, Polynomial.coe_X] at h1
      rw [if_neg h0]
      exact ⟨_, h1⟩
  · intro i k h1 h2
    have hN := B.hN i
    rw [if_neg (by omega)]
    have hX := Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ k)
    rw [Polynomial.coe_pow, Polynomial.coe_X, map_pow, xpandS_X] at hX
    by_cases h : k = B.N i
    · obtain ⟨g', hg', hp', -⟩ := Pol.geom_pole (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ B.N i) (B.hc i) (B.hNu i)
      have h3 := hX.mul (h ▸ hp')
      rw [zero_add] at h3
      refine ⟨_, h3, fun _ => ⟨0, one_pos, ?_⟩⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact (((B.isUnit_x i).pow _).mul hg').map _
    · obtain ⟨g, -, hp⟩ := Pol.geom_reg (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ k) (B.hcu i k (by
          rintro ⟨t, ht⟩
          rcases t with _ | _ | t
          · omega
          · omega
          · nlinarith))
      have h3 := (hX.mul hp).weaken 1
      rw [zero_add, zero_add] at h3
      exact ⟨_, h3, fun h' => absurd h' h⟩

end

end HT
#print axioms HT.phi_data
#print axioms HT.lambert_data
