import HTClosed
import HTRhoRes

/-!
# The closed form at a root of unity (Proposition 5.10, `prop:residue`, in the form needed)
-/

namespace HT

open LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false

section Rules
variable {W : Type*} [CommRing W] {b c : W}

lemma LocE.two : LocE b c 2 2 := by simpa using LocE.natCast (b := b) (c := c) 2
lemma LocE.four : LocE b c 4 4 := by simpa using LocE.natCast (b := b) (c := c) 4

variable {k x r o u w d m : Xser W} {k' x' r' o' u' w' d' m' : XLau (mkQ b c)}

lemma LocE.Dl (hk : LocE b c k k') (hx : LocE b c x x') (hr : LocE b c r r') :
    LocE b c (Dl k x r) (Dl k' x' r') := by
  unfold HT.Dl
  repeat' first | with_reducible assumption | with_reducible exact LocE.one | with_reducible exact LocE.two | with_reducible exact LocE.four | with_reducible apply LocE.sub |
    with_reducible apply LocE.add | with_reducible apply LocE.pow | with_reducible apply LocE.mul

lemma LocE.Nf (hk : LocE b c k k') (hx : LocE b c x x') (hr : LocE b c r r') (ho : LocE b c o o')
    (hu : LocE b c u u') (hw : LocE b c w w') (hm : LocE b c m m') :
    LocE b c (Nf k x r o u w m) (Nf k' x' r' o' u' w' m') := by
  unfold HT.Nf
  repeat' first | with_reducible assumption | with_reducible exact LocE.one | with_reducible exact LocE.two | with_reducible exact LocE.four | with_reducible apply LocE.sub |
    with_reducible apply LocE.add | with_reducible apply LocE.pow | with_reducible apply LocE.mul

lemma LocE.Nr (hk : LocE b c k k') (hx : LocE b c x x') (hr : LocE b c r r') (ho : LocE b c o o')
    (hu : LocE b c u u') (hw : LocE b c w w') (hm : LocE b c m m') :
    LocE b c (Nr k x r o u w m) (Nr k' x' r' o' u' w' m') := by
  unfold HT.Nr
  repeat' first | with_reducible assumption | with_reducible exact LocE.one | with_reducible exact LocE.two | with_reducible exact LocE.four | with_reducible apply LocE.sub |
    with_reducible apply LocE.add | with_reducible apply LocE.pow | with_reducible apply LocE.neg | with_reducible apply LocE.mul

lemma LocE.No (hk : LocE b c k k') (hx : LocE b c x x') (hr : LocE b c r r') (ho : LocE b c o o')
    (hu : LocE b c u u') (hw : LocE b c w w') (hm : LocE b c m m') :
    LocE b c (No k x r o u w m) (No k' x' r' o' u' w' m') := by
  unfold HT.No
  repeat' first | with_reducible assumption | with_reducible exact LocE.one | with_reducible exact LocE.two | with_reducible exact LocE.four | with_reducible apply LocE.sub |
    with_reducible apply LocE.add | with_reducible apply LocE.pow | with_reducible apply LocE.neg | with_reducible apply LocE.mul

lemma LocE.Xf (hk : LocE b c k k') (hx : LocE b c x x') (hr : LocE b c r r') (ho : LocE b c o o')
    (hu : LocE b c u u') (hw : LocE b c w w') (hd : LocE b c d d') (hm : LocE b c m m') :
    LocE b c (Xf k x r o u w d m) (Xf k' x' r' o' u' w' d' m') := by
  have := LocE.Nf hk hx hr ho hu hw hm
  unfold HT.Xf
  repeat' first | with_reducible assumption | with_reducible exact LocE.one | with_reducible exact LocE.two | with_reducible exact LocE.four | with_reducible apply LocE.sub |
    with_reducible apply LocE.add | with_reducible apply LocE.pow | with_reducible apply LocE.mul

lemma LocE.Xr (hk : LocE b c k k') (hx : LocE b c x x') (hr : LocE b c r r') (ho : LocE b c o o')
    (hu : LocE b c u u') (hw : LocE b c w w') (hd : LocE b c d d') (hm : LocE b c m m') :
    LocE b c (Xr k x r o u w d m) (Xr k' x' r' o' u' w' d' m') := by
  have := LocE.Nf hk hx hr ho hu hw hm
  have := LocE.Nr hk hx hr ho hu hw hm
  unfold HT.Xr
  repeat' first | with_reducible assumption | with_reducible exact LocE.one | with_reducible exact LocE.two | with_reducible exact LocE.four | with_reducible apply LocE.sub |
    with_reducible apply LocE.add | with_reducible apply LocE.pow | with_reducible apply LocE.mul

lemma LocE.Xo (hk : LocE b c k k') (hx : LocE b c x x') (hr : LocE b c r r') (ho : LocE b c o o')
    (hu : LocE b c u u') (hw : LocE b c w w') (hd : LocE b c d d') (hm : LocE b c m m') :
    LocE b c (Xo k x r o u w d m) (Xo k' x' r' o' u' w' d' m') := by
  have := LocE.No hk hx hr ho hu hw hm
  unfold HT.Xo
  repeat' first | with_reducible assumption | with_reducible exact LocE.one | with_reducible exact LocE.two | with_reducible exact LocE.four | with_reducible apply LocE.sub |
    with_reducible apply LocE.add | with_reducible apply LocE.pow | with_reducible apply LocE.mul

/-- `κ` and `x`. -/
abbrev kR (b c k : W) : XReg (mkQ b c) := ⟨PowerSeries.C (mkQ b k), 0⟩
abbrev xR (b c : W) : XReg (mkQ b c) := ⟨0, 1⟩

lemma LocE.kap (k : W) : LocE b c (evod (PowerSeries.C k)) (iotaX _ (kR b c k)) := by
  rw [evod_C]
  have h := LocE.of_re (Exp.C (b := b) (c := c) k)
  convert h using 1
  ext1
  · exact HahnSeries.ofPowerSeries_C _
  · exact map_zero _

lemma LocE.xx : LocE b c (evod PowerSeries.X) (iotaX _ (xR b c)) := by
  rw [evod_X]
  convert LocE.omega (b := b) (c := c) using 1
  ext1
  · exact map_zero _
  · exact map_one _

end Rules

section Units
variable {W : Type*} [CommRing W] {b c : W}

lemma isUnit_add_mul_nilp {S : Type*} [CommRing S] {a k z : S} (ha : IsUnit a) {L : ℕ} (hk : k ^ L = 0) :
    IsUnit (a + k * z) :=
  IsNilpotent.isUnit_add_left_of_commute (r := k * z) ⟨L, by rw [mul_pow, hk, zero_mul]⟩ ha
    (Commute.all _ _)

lemma kR_pow (k : W) (n : ℕ) : kR b c k ^ n = kR b c (k ^ n) := by
  have : ∀ y, kR b c y = algebraMap _ _ (PowerSeries.C (mkQ b y)) := fun _ => rfl
  rw [this, this, ← map_pow, ← map_pow, ← map_pow]

lemma kR_eq_zero {k : W} (h : b ∣ k) : kR b c k = 0 := by
  have : kR b c k = algebraMap _ _ (PowerSeries.C (mkQ b k)) := rfl
  rw [this, mkQ_eq_zero h, map_zero, map_zero]

lemma isUnit_one_sub_xR (hc : IsUnit (1 - c)) : IsUnit (1 - xR b c ^ 2) := by
  have h1 : (1 : XReg (mkQ b c)) - xR b c ^ 2 =
      algebraMap _ _ (1 - (PowerSeries.C (mkQ b c) + PowerSeries.X)) := by
    ext1 <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, -map_sub, -map_add]
  rw [h1]
  refine IsUnit.map _ ?_
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa using hc.map (mkQ b)

end Units

end

end HT

#print axioms HT.LocE.Xr
