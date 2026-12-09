import FareyOrbitChains
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

def beforeQ (up:Bool) (p q a b:ℕ):Bool:=if up then decide (p*b<a*q) else decide (a*q<p*b)
def checkChain (up:Bool) (a b:ℕ):List (ℕ×ℕ)→ℕ→ℕ→Bool
  | [],p,q=>beforeQ up p q a b
  | (n,j)::rs,p,q=> decide (j≤2^n) && beforeQ up p q (vertex n j).1 (vertex n j).2 &&
    checkChain up a b rs j (2^n)

theorem beforeQ_correct (up:Bool) {p q a b:ℕ} (Q:0<q) (B:0<b):
    beforeQ up p q a b=true ↔ before up ((p:ℝ)/q) ((a:ℝ)/b):=by
  have qp:0<(q:ℝ):=by exact_mod_cast Q
  have bp:0<(b:ℝ):=by exact_mod_cast B
  cases up <;> simp only [beforeQ,before,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq]
  · rw [div_lt_div_iff₀ bp qp];exact_mod_cast Iff.rfl
  · rw [div_lt_div_iff₀ qp bp];exact_mod_cast Iff.rfl

theorem checkChain_correct (up:Bool) (rs:List (ℕ×ℕ)) {p q a b:ℕ} (Q:0<q) (B:0<b):
    checkChain up a b rs p q=true ↔ chain up rs ((p:ℝ)/q) ((a:ℝ)/b):=by
  induction rs generalizing p q with
  | nil=>exact beforeQ_correct up Q B
  | cons z rs ih=>
    rcases z with ⟨n,j⟩
    simp only [checkChain,chain,Bool.and_eq_true,decide_eq_true_eq,beforeQ_correct up Q (positive n j),
      ih (Nat.two_pow_pos n),Nat.cast_pow,Nat.cast_ofNat,point,and_assoc]

theorem integer_orbit_comparison {p q a b:ℕ} (Q:0<q) (B:0<b) (P:p≤q) (A:a≤b)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (up:Bool) (k:ℕ):
    before up ((f^[k]) ((p:ℝ)/q)) ((a:ℝ)/b) ↔
    ∃rs:List (ℕ×ℕ),rs.length=k ∧ checkChain up a b rs p q=true:=by
  have qpos:0<(q:ℝ):=by exact_mod_cast Q
  have bpos:0<(b:ℝ):=by exact_mod_cast B
  have X:(p:ℝ)/q∈Icc (0:ℝ) 1:=⟨div_nonneg (by positivity) qpos.le,(div_le_one qpos).mpr (by exact_mod_cast P)⟩
  have Y:(a:ℝ)/b∈Icc (0:ℝ) 1:=⟨div_nonneg (by positivity) bpos.le,(div_le_one bpos).mpr (by exact_mod_cast A)⟩
  rw [orbit_chain_iff hf X Y]
  simp only [checkChain_correct up _ Q B]
#print axioms checkChain_correct
#print axioms integer_orbit_comparison
end MinkowskiSeparation.LevelTest
