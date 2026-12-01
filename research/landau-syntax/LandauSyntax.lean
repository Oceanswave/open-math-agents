import Mathlib

/-! Symbol counts for the arithmetic equation in MathOverflow question 498138. -/
namespace LandauSyntax

inductive Term where
  | zero
  | var (i : Fin 4)
  | succ (t : Term)
  | add (a b : Term)
  | mul (a b : Term)

def Term.size : Term → ℕ
  | .zero | .var _ => 1
  | .succ t => t.size + 1
  | .add a b | .mul a b => a.size + b.size + 1

def Term.eval (v : Fin 4 → ℕ) : Term → ℕ
  | .zero => 0
  | .var i => v i
  | .succ t => t.eval v + 1
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

theorem Term.size_pos (t : Term) : 0 < t.size := by cases t <;> simp [size]

abbrev Probe := ℕ × ℕ × ℕ × ℕ

def survey (f : ℕ → ℕ → ℕ) : Probe := (f 8 0, f 0 8, f 8 8, f 0 0)

def atoms : List Probe := [0, survey (fun x _ => x), survey (fun _ y => y)]

def combine (as bs : List Probe) : List Probe :=
  as.flatMap fun a => bs.flatMap fun b => [a + b, a * b]

def values : (n : ℕ) → List Probe
  | 0 => []
  | n+1 =>
    (if n = 0 then atoms else []) ++ (values n).map (· + 1) ++
      (List.finRange n).flatMap fun i => combine (values i.val) (values (n-i.val))
termination_by n => n
decreasing_by all_goals omega

private theorem node_mem {a b : Probe} {i j : ℕ} (hj : 0 < j)
    (ha : a ∈ values i) (hb : b ∈ values j) :
    a + b ∈ values (i+j+1) ∧ a*b ∈ values (i+j+1) := by
  let k : Fin (i+j) := ⟨i, by omega⟩
  have h : ∀ z ∈ [a+b,a*b], z ∈ values (i+j+1) := by
    intro z hz
    rw [values]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_finRange k, ?_⟩
    change z ∈ combine (values i) (values (i+j-i))
    rw [show i+j-i=j by omega]
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, hz⟩⟩
  exact ⟨h _ (by simp), h _ (by simp)⟩

private theorem surveyed (t : Term) (v : ℕ → ℕ → Fin 4 → ℕ)
    (hv : ∀ i, survey (fun x y => v x y i) ∈ atoms) :
    survey (fun x y => t.eval (v x y)) ∈ values t.size := by
  induction t with
  | zero => simp [Term.size, Term.eval, values, survey, atoms]
  | var i => simpa [Term.size, Term.eval, values] using hv i
  | succ t ih =>
    rw [Term.size, values]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_, ih, rfl⟩
  | add a b ha hb => exact (node_mem b.size_pos ha hb).1
  | mul a b ha hb => exact (node_mem b.size_pos ha hb).2

def leftBound (p : Probe) : Bool := p.1 ≥ 61 && p.2.1 ≥ 61 && p.2.2.1 ≥ 253
def rightBound (p : Probe) : Bool := p.1 ≥ 19 && p.2.1 ≥ 19 && p.2.2.1 ≥ 99 && p.2.2.2 ≥ 3

def checkSize (n : ℕ) : Bool :=
  (values n).all fun p =>
    (!leftBound p || (n == 7 && p.2.2.2 == 0)) &&
    (!rightBound p || (n == 7 && p.2.2.2 == 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ((List.range 8).all checkSize) = true := by decide +kernel

private theorem checked_at (t : Term) (v : ℕ → ℕ → Fin 4 → ℕ)
    (hv : ∀ i, survey (fun x y => v x y i) ∈ atoms) (hs : t.size ≤ 7) :
    let p := survey (fun x y => t.eval (v x y))
    (leftBound p = true → t.size = 7 ∧ p.2.2.2 = 0) ∧
    (rightBound p = true → t.size = 7 ∧ p.2.2.2 = 4) := by
  have hc := List.all_eq_true.mp checked t.size (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp hc _ (surveyed t v hv)
  generalize survey (fun x y => t.eval (v x y)) = q at *
  change ((!leftBound q || (t.size == 7 && q.2.2.2 == 0)) &&
    (!rightBound q || (t.size == 7 && q.2.2.2 == 4))) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hL, hR⟩ := h
  constructor
  · intro hp
    simpa [hp] using hL
  · intro hp
    simpa [hp] using hR

/-- Even after multiplying the signed polynomial by a positive integer and moving
common summands across the equality, the two arithmetic terms need 15 symbols. -/
theorem min_term_size (a b : Term) (k : ℕ) (hk : 0 < k)
    (he : ∀ x y u v : ℕ,
      a.eval ![x,y,u,v] + k*((u+2)*(v+2)) =
      b.eval ![x,y,u,v] + k*((x+y)*(x+y)+1)) : 15 ≤ a.size + b.size := by
  let l (x y : ℕ) : Fin 4 → ℕ := ![x,y,0,0]
  let r (u v : ℕ) : Fin 4 → ℕ := ![0,0,u,v]
  have hl (hs : a.size ≤ 7) : a.size = 7 ∧ a.eval ![0,0,0,0] = 0 := by
    apply (checked_at a l (by intro i; fin_cases i <;> decide) hs).1
    have h₁ := he 8 0 0 0
    have h₂ := he 0 8 0 0
    have h₃ := he 8 8 0 0
    change (decide (61 ≤ _) && decide (61 ≤ _) && decide (253 ≤ _)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [survey, l]
    norm_num at h₁ h₂ h₃
    omega
  have hr (hs : b.size ≤ 7) : b.size = 7 ∧ b.eval ![0,0,0,0] = 4 := by
    apply (checked_at b r (by intro i; fin_cases i <;> decide) hs).2
    have h₀ := he 0 0 0 0
    have h₁ := he 0 0 8 0
    have h₂ := he 0 0 0 8
    have h₃ := he 0 0 8 8
    change (decide (19 ≤ _) && decide (19 ≤ _) && decide (99 ≤ _) && decide (3 ≤ _)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [survey, r]
    norm_num at h₀ h₁ h₂ h₃
    omega
  by_contra! h
  have ha : 7 ≤ a.size := by by_contra! h'; have := hl (by omega); omega
  have hb : 7 ≤ b.size := by by_contra! h'; have := hr (by omega); omega
  have h₀ := he 0 0 0 0
  rw [(hl (by omega)).2, (hr (by omega)).2] at h₀
  norm_num at h₀
  omega

def landauLeft : Term := .succ (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
def landauRight : Term := .mul (.succ (.succ (.var 2))) (.succ (.succ (.var 3)))

/-- Four quantifier/binder pairs and one comparison add nine symbols. -/
theorem attained : 9 + landauLeft.size + landauRight.size = 24 := rfl

#print axioms min_term_size
end LandauSyntax
