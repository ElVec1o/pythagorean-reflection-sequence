/-
DevLength.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevLower, DevConstruct.

Theorem thm:length of deviation_depth.tex, complete, and eq. (conj).

* `conj_tau` (eq:conj): (ℓ, P) τ_A (ℓ, P)⁻¹ = τ_{A'}, A' = εt^k A for ℓ = εt^k and
  A' = −εt^{k+1} Ā for ℓ = εt^kσ (`conjA`).
* `tau_mem` (thm:length(b), membership): τ_A ∈ G for every A ∈ 2Λ, A ≠ 0.
* `length_lower` (DevLower; thm:length(b), inequality).
* `length_exact` (thm:length(c)): if ord A ≤ 0 ≤ deg A then ℓ(τ_A) = Φ(A/2).
* `conj_lower`, `conj_attained` ("in particular"): no element g τ_A g⁻¹ (g ∈ G, or indeed any
  g ∈ L ⋉ Λ) has length < Φ(A/2), and some g ∈ G gives length exactly Φ(A/2).
-/
import DevLower
import DevConstruct

namespace Dev

/-! ## eq. (conj) -/

/-- A' with ℓ τ_A ℓ⁻¹ = τ_{A'} -/
def conjA (l : LEl) (A : Int → Int) (j : Int) : Int :=
  if l.refl then (if l.neg then A (l.k + 1 - j) else -A (l.k + 1 - j))
  else (if l.neg then -A (j - l.k) else A (j - l.k))

theorem fun_arg {A : Int → Int} {x y : Int} (h : x = y) : A x = A y := h ▸ rfl

theorem act_Dop (l : LEl) (A : Int → Int) (j : Int) : act l (Dop A) j = Dop (conjA l A) j := by
  rcases l with ⟨n, k, r⟩
  cases n <;> cases r
  · show A (j - k) - A (j - k + 1) = A (j - k) - A (j + 1 - k)
    rw [fun_arg (A := A) (show j - k + 1 = j + 1 - k by omega)]
  · show A (k - j) - A (k - j + 1) = -A (k + 1 - j) - -A (k + 1 - (j + 1))
    rw [fun_arg (A := A) (show k - j + 1 = k + 1 - j by omega),
      fun_arg (A := A) (show k + 1 - (j + 1) = k - j by omega)]; omega
  · show -(A (j - k) - A (j - k + 1)) = -A (j - k) - -A (j + 1 - k)
    rw [fun_arg (A := A) (show j - k + 1 = j + 1 - k by omega)]; omega
  · show -(A (k - j) - A (k - j + 1)) = A (k + 1 - j) - A (k + 1 - (j + 1))
    rw [fun_arg (A := A) (show k - j + 1 = k + 1 - j by omega),
      fun_arg (A := A) (show k + 1 - (j + 1) = k - j by omega)]; omega

theorem act_negF (a : LEl) (Q : Int → Int) (j : Int) : act a (fun i => -Q i) j = -act a Q j := by
  unfold act; cases a.neg <;> cases a.refl <;> simp

/-- **eq. (conj)** -/
theorem conj_tau (g : GEl) (A : Int → Int) :
    GEl.mul (GEl.mul g (tau A)) (GEl.inv g) = tau (conjA g.l A) := by
  apply GEl.ext'
  · show LEl.mul (LEl.mul g.l LEl.one) (LEl.inv g.l) = LEl.one
    rw [LEl.mul_one, LEl.mul_inv]
  · intro j
    show g.P j + act g.l (Dop A) j + act (LEl.mul g.l LEl.one) (fun j => -act (LEl.inv g.l) g.P j) j
      = Dop (conjA g.l A) j
    rw [LEl.mul_one, act_negF, ← act_mul, LEl.mul_inv, act_one, act_Dop]; omega

theorem conjA_inv (l : LEl) (A : Int → Int) (j : Int) :
    conjA (LEl.inv l) (conjA l A) j = A j := by
  rcases l with ⟨n, k, r⟩
  cases n <;> cases r
  · show A (j - -k - k) = A j
    exact fun_arg (by omega)
  · show - -A (k + 1 - (k + 1 - j)) = A j
    rw [fun_arg (A := A) (show k + 1 - (k + 1 - j) = j by omega)]; omega
  · show - -A (j - -k - k) = A j
    rw [fun_arg (A := A) (show j - -k - k = j by omega)]; omega
  · show A (k + 1 - (k + 1 - j)) = A j
    exact fun_arg (by omega)

/-! ## reaching every vertex, and walking back -/

def rep2 (a b : Gen) : Nat → List Gen
  | 0 => []
  | n + 1 => a :: b :: rep2 a b n

theorem endV_xh (a : Bool) : ∀ (n : Nat) (c : Int),
    endV ⟨a, c, false⟩ (rep2 .x .h n) = ⟨a, c + n, false⟩
  | 0, c => by simp [rep2, endV]
  | n + 1, c => by
    show endV (step (step ⟨a, c, false⟩ .x) .h) (rep2 .x .h n) = _
    rw [st_x, Bool.not_false, st_ref_h, endV_xh a n (c + 1)]
    rw [show c + 1 + (n : Int) = c + ((n + 1 : Nat) : Int) by omega]

theorem endV_hx (a : Bool) : ∀ (n : Nat) (c : Int),
    endV ⟨a, c, false⟩ (rep2 .h .x n) = ⟨a, c - n, false⟩
  | 0, c => by simp [rep2, endV]
  | n + 1, c => by
    show endV (step (step ⟨a, c, false⟩ .h) .x) (rep2 .h .x n) = _
    rw [st_rot_h, st_x, Bool.not_true, endV_hx a n (c - 1)]
    rw [show c - 1 - (n : Int) = c - ((n + 1 : Nat) : Int) by omega]

theorem reach (v : LEl) : ∃ u, endV LEl.one u = v := by
  have h0 : ∃ u0, endV LEl.one u0 = ⟨false, v.k, false⟩ := by
    by_cases hk : 0 ≤ v.k
    · refine ⟨rep2 .x .h v.k.toNat, ?_⟩
      rw [show LEl.one = ⟨false, 0, false⟩ from rfl, endV_xh]
      rw [show (0 : Int) + (v.k.toNat : Int) = v.k by omega]
    · refine ⟨rep2 .h .x (-v.k).toNat, ?_⟩
      rw [show LEl.one = ⟨false, 0, false⟩ from rfl, endV_hx]
      rw [show (0 : Int) - ((-v.k).toNat : Int) = v.k by omega]
  obtain ⟨u0, hu0⟩ := h0
  rcases v with ⟨n, k, r⟩
  cases n <;> cases r
  · exact ⟨u0, hu0⟩
  · refine ⟨u0 ++ [.x], ?_⟩
    rw [endV_append, hu0]; show step _ .x = _; rw [st_x]; rfl
  · refine ⟨u0 ++ [.x, .y], ?_⟩
    rw [endV_append, hu0]; show step (step _ .x) .y = _; rw [st_x, st_y]; rfl
  · refine ⟨u0 ++ [.x, .y, .x], ?_⟩
    rw [endV_append, hu0]; show step (step (step _ .x) .y) .x = _; rw [st_x, st_y, st_x]; rfl

theorem walk_back : ∀ (u : List Gen) (v : LEl),
    endV (endV v u) u.reverse = v ∧ ∀ j, charge (endV v u) u.reverse j = -charge v u j
  | [], v => ⟨rfl, fun j => by show (0 : Int) = -0; decide⟩
  | s :: u, v => by
    obtain ⟨h1, h2⟩ := walk_back u (step v s)
    have hp := charge_pair v s
    rw [show endV v (s :: u) = endV (step v s) u from rfl, List.reverse_cons]
    refine ⟨?_, fun j => ?_⟩
    · rw [endV_append, h1]; exact step_step v s
    · have e : charge v (s :: u) j = (if s = Gen.h then gam v j else 0) + charge (step v s) u j :=
        charge_cons v s u j
      have e2 := hp j
      rw [charge_cons] at e2
      rw [charge_append, h2, h1, e]; omega

/-- a closed walk from any vertex can be moved to start at 1, keeping the collected A -/
theorem walk_to_one {v : LEl} {W : List Gen} (hc : endV v W = v) :
    ∃ w, endV LEl.one w = LEl.one ∧ ∀ j, charge LEl.one w j = charge v W j := by
  obtain ⟨u, hu⟩ := reach v
  obtain ⟨b1, b2⟩ := walk_back u LEl.one
  rw [hu] at b1 b2
  refine ⟨u ++ (W ++ u.reverse), ?_, fun j => ?_⟩
  · rw [endV_append, endV_append, hu, hc, b1]
  · rw [charge_append, charge_append, hu, hc, b2]; omega

/-! ## thm:length -/

theorem measure_nat {b : Int → Int} {p : Int} {s : Nat} :
    sumI (prof b p s) p (s + 1) ≤ ((sumI (prof b p s) p (s + 1)).toNat : Int) := by omega

/-- **thm:length(b), membership**: τ_A ∈ G for every A ∈ 2Λ, A ≠ 0 -/
theorem tau_mem {A b : Int → Int} {p : Int} {s : Nat} (hAb : ∀ j, A j = 2 * b j)
    (hs : IsSpan b p s) : ∃ w, eval w = tau A := by
  obtain ⟨v, W, hc, hch, _, _, _⟩ := construct p s _ b hs measure_nat
  obtain ⟨w, h1, h2⟩ := walk_to_one hc
  exact ⟨w, (eval_eq_tau (finSupp_of_two hAb hs.fin)).2
    ⟨h1, fun j => by rw [h2, hch, hAb]⟩⟩

/-- **thm:length(c)**: if ord A ≤ 0 ≤ deg A then ℓ(τ_A) = Φ(A/2) -/
theorem length_exact {A b : Int → Int} {p : Int} {s : Nat} (hAb : ∀ j, A j = 2 * b j)
    (hs : IsSpan b p s) (h0 : p ≤ 0 ∧ 0 ≤ p + s) :
    ∃ n : Nat, IsLen (tau A) n ∧ (n : Int) = PhiW b p s := by
  obtain ⟨v, W, hc, hch, hlen, hone, _⟩ := construct p s _ b hs measure_nat
  obtain ⟨w1, w2, rfl, hw1⟩ := mem_path_split (hone h0.1 h0.2)
  obtain ⟨r1, r2⟩ := rotate_closed v w1 w2 hc
  rw [hw1] at r1 r2
  have hw : eval (w2 ++ w1) = tau A :=
    (eval_eq_tau (finSupp_of_two hAb hs.fin)).2 ⟨r1, fun j => by rw [r2, hch, hAb]⟩
  have hl : ((w2 ++ w1).length : Int) = PhiW b p s := by
    rw [← hlen]; simp only [List.length_append]; omega
  refine ⟨(w2 ++ w1).length, ⟨⟨w2 ++ w1, hw, rfl⟩, fun w' hw' => ?_⟩, hl⟩
  have := length_lower hAb hs hw'
  omega

/-- **"in particular", lower half**: no conjugate g τ_A g⁻¹ is shorter than Φ(A/2) -/
theorem conj_lower {A b : Int → Int} {p : Int} {s : Nat} (hAb : ∀ j, A j = 2 * b j)
    (hs : IsSpan b p s) (g : GEl) {w : List Gen}
    (hw : eval w = GEl.mul (GEl.mul g (tau A)) (GEl.inv g)) : PhiW b p s ≤ (w.length : Int) := by
  rw [conj_tau] at hw
  have hm : evalFrom ⟨LEl.inv g.l, fun _ => 0⟩ w =
      GEl.mul ⟨LEl.inv g.l, fun _ => 0⟩ (tau (conjA g.l A)) := by rw [evalFrom_mul, hw]
  obtain ⟨h1, h2⟩ := evalFrom_spec ⟨LEl.inv g.l, fun _ => 0⟩ w
  have hcl : endV (LEl.inv g.l) w = LEl.inv g.l := by
    rw [← h1, hm]; exact LEl.mul_one _
  have hD : ∀ j, Dop (charge (LEl.inv g.l) w) j = Dop A j := by
    intro j
    have e := h2 j
    rw [hm] at e
    have e' : act (LEl.inv g.l) (Dop (conjA g.l A)) j = Dop (charge (LEl.inv g.l) w) j := by
      have : (0 : Int) + act (LEl.inv g.l) (Dop (conjA g.l A)) j =
          0 + Dop (charge (LEl.inv g.l) w) j := e
      omega
    rw [← e', act_Dop]
    unfold Dop; rw [conjA_inv, conjA_inv]
  have hch := Dop_inj (charge_fin _ _) (finSupp_of_two hAb hs.fin) hD
  exact lower_bound w.length _ w b p s (Nat.le_refl _) hcl (fun j => (hch j).trans (hAb j)) hs

/-- **"in particular", upper half**: some conjugate g τ_A g⁻¹, g ∈ G, has length exactly Φ(A/2) -/
theorem conj_attained {A b : Int → Int} {p : Int} {s : Nat} (hAb : ∀ j, A j = 2 * b j)
    (hs : IsSpan b p s) : ∃ (u : List Gen) (n : Nat),
      IsLen (GEl.mul (GEl.mul (eval u) (tau A)) (GEl.inv (eval u))) n ∧ (n : Int) = PhiW b p s := by
  obtain ⟨u, hu⟩ := reach ⟨false, -p, false⟩
  have hl : (eval u).l = ⟨false, -p, false⟩ := by
    have : (eval u).l = endV LEl.one u := (evalFrom_spec GEl.one u).1
    rw [this, hu]
  let b' : Int → Int := fun k => b (k + p)
  have hs' : IsSpan b' 0 s := by
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · show b (0 + p) ≠ 0; rw [show (0 : Int) + p = p by omega]; exact hs.1
    · show b (0 + s + p) ≠ 0; rw [show (0 : Int) + s + p = p + s by omega]; exact hs.2.1
    · have := hs.2.2 (k + p) hk; omega
  have hphi : PhiW b' 0 s = PhiW b p s := by
    have := PhiW_shift b p p s
    rw [show p - p = (0 : Int) by omega] at this; exact this
  have he : tau (conjA (eval u).l A) = tau (fun k => 2 * b' k) := by
    rw [hl]; unfold tau; congr 1; funext j
    show Dop (fun j => A (j - -p)) j = Dop (fun k => 2 * b (k + p)) j
    show A (j - -p) - A (j + 1 - -p) = 2 * b (j + p) - 2 * b (j + 1 + p)
    rw [hAb, hAb, fun_arg (A := b) (show j - -p = j + p by omega),
      fun_arg (A := b) (show j + 1 - -p = j + 1 + p by omega)]
  obtain ⟨n, hn, hn'⟩ := length_exact (A := fun k => 2 * b' k) (fun _ => rfl) hs'
    ⟨Int.le_refl _, by omega⟩
  refine ⟨u, n, ?_, by rw [hn', hphi]⟩
  rw [conj_tau, he]; exact hn

end Dev
