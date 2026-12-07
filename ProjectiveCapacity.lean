import ForbiddenQuartets
namespace MinkowskiProjective
open Finset Set OMA.S_oeis_a048820
def bits (s : ℕ) : Finset ℕ:=(range 64).filter fun i=>s.testBit i=true
noncomputable def active (s : ℕ) (f : ℝ→ℝ) (n j : ℕ) : Finset ℕ:=by
  classical
  exact (bits s).filter (Occupied f n j 6)

def Capacity (s k : ℕ) : Prop:=∀ {f : ℝ→ℝ},IsMinkowskiQuestionMark f → ∀ n j,(active s f n j).card≤k
theorem easy {s k : ℕ} (h : (bits s).card≤k) : Capacity s k := by
  classical
  intro f hf n j
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans h

private theorem missing {s i : ℕ} {f : ℝ→ℝ} {n j : ℕ} (no : ¬Occupied f n j 6 i) :
    active s f n j=active (s ^^^ 2^i) f n j := by
  classical
  ext a
  by_cases e : a=i
  · subst a;simp [active,no]
  · simp [active,bits,Nat.testBit_xor,Nat.testBit_two_pow,e,Ne.symm e]

theorem cut {s k : ℕ} {q : Four ℕ} (bad : Forbidden 6 q)
    (a : Capacity (s ^^^ 2^q.a) k) (b : Capacity (s ^^^ 2^q.b) k)
    (c : Capacity (s ^^^ 2^q.c) k) (d : Capacity (s ^^^ 2^q.d) k) : Capacity s k := by
  intro f hf n j
  by_cases oa : Occupied f n j 6 q.a
  · by_cases ob : Occupied f n j 6 q.b
    · by_cases oc : Occupied f n j 6 q.c
      · have od := fun hd=>forbids bad hf n j ⟨oa,ob,oc,hd⟩
        rw [missing od];exact d hf n j
      · rw [missing oc];exact c hf n j
    · rw [missing ob];exact b hf n j
  · rw [missing oa];exact a hf n j

theorem combine {a b i j : ℕ} (ha : Capacity a i) (hb : Capacity b j) : Capacity (a ||| b) (i+j) := by
  classical
  intro f hf n z
  have eq : active (a ||| b) f n z=active a f n z ∪ active b f n z:=by
    ext u
    simp only [active,bits,Finset.mem_filter,Finset.mem_union,Nat.testBit_or,Bool.or_eq_true]
    tauto
  rw [eq]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (ha hf n z) (hb hf n z))
#print axioms cut
end MinkowskiProjective

