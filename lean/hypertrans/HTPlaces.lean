import HTLocal
import HTLambert

/-!
# The two standard places: `W(k)`, `k` algebraically closed of characteristic `p`, and `k⟦X⟧`, `k`
algebraically closed of characteristic `0`
-/

namespace HT

open Filter

noncomputable section

/-- A discrete valuation ring `W` of characteristic zero with enough roots of unity gives a `RootPlace`. -/
def RootPlace.ofDVR {W : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    (π : W) (hirr : Irreducible π) (N : ℕ → ℕ) (c : ℕ → W) (hN : ∀ i, i + 3 ≤ N i)
    (hodd : ∀ i, Odd (N i)) (hc : ∀ i, c i ^ N i = 1) (hNu : ∀ i, IsUnit (N i : W))
    (hcu : ∀ i j, ¬ N i ∣ j → IsUnit (1 - c i ^ j)) (hdist : ∀ i j, i ≠ j → IsUnit (c i - c j)) :
    RootPlace W W where
  π := π
  hsep := dvr_sep hirr
  v := realVal W
  hv := realVal_nonneg
  hunit := realVal_isUnit
  hπ := by simpa using realVal_unit_mul_pow hirr 1 isUnit_one 1
  hred := dvr_red hirr _ realVal_nonneg
  N := N
  c := c
  hN := hN
  hodd := hodd
  hc := hc
  hNu := hNu
  hcu := hcu
  hdist := fun i j h => realVal_of_isUnit _ (hdist i j h)

/-- The place `W(k)`, uniformiser `p`. -/
theorem exists_place_witt (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [IsAlgClosed k] : ∃ B : RootPlace (WittVector p k) (WittVector p k), B.π = p := by
  have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
  let N : ℕ → ℕ := fun i => 2 * (p * (i + 1)) + 1
  have hNi : ∀ i, i + 3 ≤ N i := fun i => by
    have := hp.out.two_le
    simp only [N]; nlinarith
  have hNp : ∀ i, ¬ p ∣ N i := fun i h => by
    have := (Nat.dvd_add_right ((dvd_mul_right p (i + 1)).mul_left 2)).1 h
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  have hNinj : ∀ i j, N i = N j → i = j := fun i j h => by
    simp only [N] at h
    have := Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.eq_of_mul_eq_mul_left two_pos
      (Nat.add_right_cancel h))
    omega
  have hroot : ∀ i, ∃ ξ : k, IsPrimitiveRoot ξ (N i) := fun i => by
    have : NeZero ((N i : ℕ) : k) := ⟨by rw [Ne, CharP.cast_eq_zero_iff k p]; exact hNp i⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot k (N i)
  choose ξ hξ using hroot
  let c : ℕ → WittVector p k := fun i => WittVector.teichmuller p (ξ i)
  have hc0 : ∀ i, WittVector.constantCoeff (c i) = ξ i := fun i =>
    WittVector.teichmuller_coeff_zero p (ξ i)
  refine ⟨RootPlace.ofDVR (p : WittVector p k) hirr N c hNi (fun i => ⟨_, rfl⟩) (fun i => ?_)
    (fun i => witt_isUnit_natCast p k (hNp i)) (fun i j h => ?_) (fun i j hij => ?_), rfl⟩
  · change WittVector.teichmuller p (ξ i) ^ N i = 1
    rw [← map_pow, (hξ i).pow_eq_one, map_one]
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (1 - c i ^ j) ≠ 0
    rw [map_sub, map_one, map_pow, hc0, sub_ne_zero]
    exact fun h' => h ((hξ i).dvd_of_pow_eq_one j h'.symm)
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (c i - c j) ≠ 0
    rw [map_sub, hc0, hc0, sub_ne_zero]
    intro h
    apply hij
    apply hNinj
    rw [(hξ i).eq_orderOf, (hξ j).eq_orderOf, h]

/-- The place `k⟦X⟧`, uniformiser `X`. -/
theorem exists_place_powerSeries (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ B : RootPlace (PowerSeries k) (PowerSeries k), B.π = PowerSeries.X := by
  have hu : ∀ x : k, x ≠ 0 → IsUnit (PowerSeries.C x) := fun x hx => (IsUnit.mk0 x hx).map _
  let N : ℕ → ℕ := fun i => 2 * (i + 1) + 1
  have hroot : ∀ i, ∃ ξ : k, IsPrimitiveRoot ξ (N i) := fun i => by
    have : NeZero ((N i : ℕ) : k) := ⟨Nat.cast_ne_zero.2 (by simp [N])⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot k (N i)
  choose ξ hξ using hroot
  refine ⟨RootPlace.ofDVR PowerSeries.X PowerSeries.X_irreducible N (fun i => PowerSeries.C (ξ i))
    (fun i => by simp only [N]; omega) (fun i => ⟨_, rfl⟩) (fun i => ?_) (fun i => ?_)
    (fun i j h => ?_) (fun i j hij => ?_), rfl⟩
  · rw [← map_pow, (hξ i).pow_eq_one, map_one]
  · rw [← map_natCast (PowerSeries.C (R := k))]
    exact hu _ (Nat.cast_ne_zero.2 (by simp [N]))
  · rw [← map_pow, ← map_one (PowerSeries.C (R := k)), ← map_sub]
    exact hu _ (sub_ne_zero.2 fun h' => h ((hξ i).dvd_of_pow_eq_one j h'.symm))
  · rw [← map_sub]
    refine hu _ (sub_ne_zero.2 fun h => hij ?_)
    have : N i = N j := by rw [(hξ i).eq_orderOf, (hξ j).eq_orderOf, h]
    simp only [N] at this
    omega

end

end HT

#print axioms HT.exists_place_witt
#print axioms HT.exists_place_powerSeries
