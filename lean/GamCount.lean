/-
GamCount.lean  --  core Lean 4 (v4.13.0); imports `GamCode`, `GamLengthSb`.

gamma.tex, Proposition `prop:rational`, the growth series:
  σ_H(z) = (1-z²)⁴(1+2z-z²) / ((1-4z²+z⁴)²(1-2z-z²)),   σ_b(z) = (1+z) σ_H(z),
where σ_H is the growth series of (Γ⁺, S₀) and σ_b that of (Γ, S_b), with TRUE word lengths.

  `sphereH n` : an explicit duplicate-free list of exactly the elements of Γ⁺ with |g|_{S₀} = n
                (`mem_sphereH`, `sphereH_pw`); `sigmaH n` is its length, i.e. the n-th coefficient
                of σ_H;
  `sigmaH_rational` : Den · σ_H = Num (all coefficients), `sigmaH_isRatDeg` : `IsRatDeg σ_H 10`;
  `sphereB n` : the same for (Γ, S_b) (`mem_sphereB`, `sphereB_pw`), `sigmaB_eq` : σ_b = (1+z)σ_H,
                `sigmaB_rational`, `sigmaB_isRatDeg`;
  `sigmaH_values`, `sigmaB_values` : the first 15 coefficients are the BFS values printed in
                gamma.tex (by the series identity plus a kernel `decide`, no enumeration).
Not formalised: the growth rate 1+√2 (location of the smallest root of the denominator; real
analysis), and the identification of the affine model with the plane isometries (see `GamModel`).
No `sorry`, no `native_decide`, no new axioms.
-/
import GamCode
import GamLengthSb

namespace GamCount

open GammaMetric GamModel GamLengthH GamLengthSb GamEnum GamCode GamSeries BodartRational

/-! ## Γ⁺ with S₀ -/

def sphereH (n : Nat) : List G := (codes n).map decode

theorem mem_sphereH (n : Nat) (g : G) : g ∈ sphereH n ↔ g.s = true ∧ wordLengthH g = n := by
  unfold sphereH
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [codes_spec] at hp
    exact ⟨rfl, by rw [wordLengthH_eq _ rfl, E_decode hp.1]; exact hp.2⟩
  · rintro ⟨hs, hl⟩
    obtain ⟨p, hv, rfl⟩ := encode g hs
    refine ⟨p, (codes_spec n p).2 ⟨hv, ?_⟩, rfl⟩
    rw [wordLengthH_eq _ hs, E_decode hv] at hl
    exact hl

theorem sphereH_pw (n : Nat) : (sphereH n).Pairwise (· ≠ ·) := by
  unfold sphereH
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun ha hb hne e => hne ?_) (codes_pw n)
  exact decode_inj ((codes_spec n _).1 ha).1 ((codes_spec n _).1 hb).1 e

/-- the n-th coefficient of σ_H: the number of elements of Γ⁺ of S₀-length n -/
def sigmaH (n : Nat) : Int := (sphereH n).length

theorem sigmaH_codes (n : Nat) : sigmaH n = (codes n).length := by
  unfold sigmaH sphereH; rw [List.length_map]

theorem sigmaH_rational (n : Nat) : conv (pc Den) sigmaH n = pc Num n := by
  have e : sigmaH = fun m => ((codes m).length : Int) := funext sigmaH_codes
  rw [e]; exact codes_series n

theorem sigmaH_isRatDeg : IsRatDeg sigmaH 10 := by
  have e : sigmaH = fun m => conv SC tC m + conv tC PC m :=
    funext fun m => by rw [sigmaH_codes, count_codes]
  rw [e]
  exact isRatDeg_c tC ntC SC PC rec1 rec2 rec3 rec4

theorem Den0 : pc Den 0 = 1 := by rw [Den_list]; rfl

theorem sigmaH_values : ∀ n, n < 15 → sigmaH n = pc bfsH n := by
  intro n hn
  exact agree_upto (pc Den) sigmaH (pc bfsH) Den0 14
    (fun m hm => by rw [sigmaH_rational, bfsH_solves m (by omega)]) n (by omega)

/-! ## Γ with S_b -/

def sphereB (n : Nat) : List G :=
  sphereH n ++ (if 1 ≤ n then (sphereH (n - 1)).map actNu else [])

theorem mem_sphereB (n : Nat) (g : G) : g ∈ sphereB n ↔ wordLengthB g = n := by
  unfold sphereB
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨hs, hl⟩ := (mem_sphereH n g).1 h
      rw [lengthB_pos g hs, hl]
    · split at h
      · rw [List.mem_map] at h
        obtain ⟨h', hh, rfl⟩ := h
        obtain ⟨hs, hl⟩ := (mem_sphereH _ h').1 hh
        rw [lengthB_neg h' hs, hl]; omega
      · exact absurd h (List.not_mem_nil _)
  · intro hl
    rcases split g with ⟨hs, _⟩ | ⟨hs, hs', e⟩
    · left
      exact (mem_sphereH n g).2 ⟨hs, by rw [← lengthB_pos g hs, hl]⟩
    · right
      have h1 := lengthB_neg (actNu g) hs'
      rw [e, hl] at h1
      rw [if_pos (by omega), List.mem_map]
      exact ⟨actNu g, (mem_sphereH _ _).2 ⟨hs', by omega⟩, e⟩

theorem sphereB_pw (n : Nat) : (sphereB n).Pairwise (· ≠ ·) := by
  unfold sphereB
  rw [List.pairwise_append]
  refine ⟨sphereH_pw n, ?_, ?_⟩
  · split
    · rw [List.pairwise_map]
      exact (sphereH_pw _).imp (fun {a b} hne e => hne (by rw [← nu_sq a, e, nu_sq b]))
    · exact List.Pairwise.nil
  · intro a ha b hb e
    have hs := ((mem_sphereH n a).1 ha).1
    split at hb
    · rw [List.mem_map] at hb
      obtain ⟨h', hh, rfl⟩ := hb
      have hs' := ((mem_sphereH _ h').1 hh).1
      have : a.s = (actNu h').s := by rw [e]
      rw [hs] at this
      change true = !h'.s at this
      rw [hs'] at this
      exact Bool.noConfusion this
    · exact absurd hb (List.not_mem_nil _)

/-- the n-th coefficient of σ_b: the number of elements of Γ of S_b-length n -/
def sigmaB (n : Nat) : Int := (sphereB n).length

/-- `σ_b = (1+z) σ_H` -/
theorem sigmaB_eq (n : Nat) : sigmaB n = conv (pc [1, 1]) sigmaH n := by
  rw [conv_one_plus_z]
  unfold sigmaB sphereB sigmaH
  rw [List.length_append]
  split
  · rw [List.length_map]; omega
  · simp

theorem sigmaB_rational (n : Nat) : conv (pc Den) sigmaB n = pc (pmul [1, 1] Num) n := by
  have e : sigmaB = fun m => conv (pc [1, 1]) sigmaH m := funext sigmaB_eq
  rw [e]
  exact one_plus_z sigmaH sigmaH_rational n

theorem sigmaB_isRatDeg : IsRatDeg sigmaB 11 := by
  have e : sigmaB = fun m => conv (pc [1, 1]) sigmaH m := funext sigmaB_eq
  rw [e]
  exact isRatDeg_one_plus_z sigmaH sigmaH_rational

theorem sigmaB_values : ∀ n, n < 15 → sigmaB n = pc bfsB n := by
  intro n hn
  exact agree_upto (pc Den) sigmaB (pc bfsB) Den0 14
    (fun m hm => by rw [sigmaB_rational, bfsB_solves m (by omega)]) n (by omega)

/-- **Proposition `prop:rational` (series part), in the model.**  For every `n`, `sphereH n`
lists without repetition exactly the elements of `Γ⁺` of `S₀`-length `n`, `sphereB n` those of
`Γ` of `S_b`-length `n`; their numbers `σ_H(n)`, `σ_b(n)` satisfy `Den·σ_H = Num` and
`σ_b = (1+z)σ_H`, where (`GamSeries.Den_eq`, `Num_eq`) `Den = (1-4z²+z⁴)²(1-2z-z²)` and
`Num = (1-z²)⁴(1+2z-z²)` as coefficient lists. -/
theorem prop_rational :
    (∀ n g, g ∈ sphereH n ↔ g.s = true ∧ wordLengthH g = n) ∧ (∀ n, (sphereH n).Pairwise (· ≠ ·)) ∧
    (∀ n g, g ∈ sphereB n ↔ wordLengthB g = n) ∧ (∀ n, (sphereB n).Pairwise (· ≠ ·)) ∧
    Den = pmul (pmul [1, 0, -4, 0, 1] [1, 0, -4, 0, 1]) [1, -2, -1] ∧
    Num = pmul (pmul (pmul [1, 0, -1] [1, 0, -1]) (pmul [1, 0, -1] [1, 0, -1])) [1, 2, -1] ∧
    (∀ n, conv (pc Den) sigmaH n = pc Num n) ∧
    (∀ n, sigmaB n = conv (pc [1, 1]) sigmaH n) :=
  ⟨mem_sphereH, sphereH_pw, mem_sphereB, sphereB_pw, Den_eq, Num_eq, sigmaH_rational, sigmaB_eq⟩

end GamCount

#print axioms GamCount.mem_sphereH
#print axioms GamCount.sphereH_pw
#print axioms GamCount.sigmaH_rational
#print axioms GamCount.sigmaH_isRatDeg
#print axioms GamCount.sigmaH_values
#print axioms GamCount.mem_sphereB
#print axioms GamCount.sphereB_pw
#print axioms GamCount.sigmaB_eq
#print axioms GamCount.sigmaB_rational
#print axioms GamCount.sigmaB_isRatDeg
#print axioms GamCount.sigmaB_values
#print axioms GamCount.prop_rational
