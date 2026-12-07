import SplitRow
import EightSeed
namespace PrimeFourthCover.Seven
open PrimeFourthRows PrimeFourthBand PrimeFourthWide PrimeFourthChunks PrimeFourthWindows Finset
open PrimeFourthUniversal.Cross (cap_bit)
def maxQ : ℕ := 360000000
def ps := (primeList.filter (fun p => decide (PrimeFourthCover.W p < maxQ))).reverse
def sixTable := tableWide maxQ 6 (ps.map PrimeFourthCover.W)
def baseWord (k : ℕ) := sixTable[k]?.getD 0

theorem base_sound {k q : ℕ} (n : k ≤ 6) (small : q < maxQ) (hit : (baseWord k).testBit q=true) : Reach k q := by
  have sub : ps.toFinset⊆primes.toFinset := by rw [primes_explicit];decide +kernel
  unfold baseWord sixTable at hit
  rw [table_correct _ _ _ (by decide) n,segment_bit] at hit
  have bit := (Bool.and_eq_true_iff.mp hit).2
  have rep := row_spec maxQ ps (by decide +kernel) k q small.le
  rw [rows_whole _ _ _ _ small.le] at rep
  have wm : PrimeFourthCover.W = (fun p : ℕ => p^4/240) := rfl
  obtain ⟨T,st,card,weight⟩ := rep.mp (by simpa only [zero_mul,zero_add,wm] using bit)
  exact ⟨T,st.trans sub,card,weight⟩

abbrev Tile := ℕ×List ℕ
def valid (lo hi : ℕ) (v : Tile) :=
  let f:=v.2.toFinset
  decide (f.card=v.2.length ∧ 1 ≤ v.2.length ∧ v.2.length ≤ 7 ∧ (∑ p∈f,PrimeFourthCover.W p)=v.1 ∧
    f⊆primeList.toFinset ∧ v.1 ≤ lo ∧ hi-v.1 < maxQ) && v.2.all (fun p => decide (hi-v.1 < PrimeFourthCover.W p))
def part (lo w : ℕ) (v : Tile) := capWord (baseWord (7-v.2.length) >>> (lo-v.1)) w
def layer (lo w : ℕ) : List Tile → ℕ
  | [] => 0
  | v::vs => part lo w v ||| layer lo w vs
def rescue (lo : ℕ) : Option ℕ → ℕ
  | none => 0
  | some t => if lo ≤ t then 1 <<< (t-lo) else 0

theorem one_tile {lo hi q : ℕ} {v : Tile} (ok : valid lo hi v=true) (l : lo ≤ q) (h : q ≤ hi)
    (hit : (part lo (hi+1-lo) v).testBit (q-lo)=true) : Reach 7 q := by
  obtain ⟨spec,absent⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨num,nz,bound,weight,sub,start,below⟩ := of_decide_eq_true spec
  simp only [part,cap_bit,Nat.testBit_shiftRight,Bool.and_eq_true] at hit
  have eq : lo-v.1+(q-lo)=q-v.1 := by omega
  rw [eq] at hit
  obtain ⟨T,ts,ct,wt⟩ := base_sound (k:=7-v.2.length) (by omega) (by omega : q-v.1 < maxQ) hit.1
  have dis : Disjoint T v.2.toFinset := by
    rw [Finset.disjoint_left]
    intro p pt pf
    have bigger := of_decide_eq_true (List.all_eq_true.mp absent p (List.mem_toFinset.mp pf))
    have least := Finset.single_le_sum (f:=PrimeFourthCover.W) (fun i _ => Nat.zero_le _) pt
    rw [wt] at least; omega
  refine ⟨T∪v.2.toFinset,Finset.union_subset ts (primes_explicit ▸ sub),?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,ct,num];omega
  · rw [Finset.sum_union dis,weight,wt];omega

theorem layer_hit {lo hi q : ℕ} (vs : List Tile) (cert : vs.all (valid lo hi)=true) (l : lo ≤ q) (h : q ≤ hi)
    (hit : (layer lo (hi+1-lo) vs).testBit (q-lo)=true) : Reach 7 q := by
  induction vs with
  | nil => simp [layer] at hit
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp cert
    rcases Bool.or_eq_true_iff.mp (by simpa only [layer,Nat.testBit_or] using hit) with yes|rest
    · exact one_tile head l h yes
    · exact ih tail rest

theorem band {lo hi q : ℕ} (vs : List Tile) (e : Option ℕ) (backup : ∀ t∈e,Reach 7 t)
    (ok : vs.all (valid lo hi)=true) (mask : layer lo (hi+1-lo) vs ||| rescue lo e=(1 <<< (hi+1-lo))-1)
    (l : lo ≤ q) (h : q ≤ hi) : Reach 7 q := by
  have eq := congrArg (fun x : ℕ => x.testBit (q-lo)) mask
  simp only [Nat.testBit_or,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : q-lo < hi+1-lo),Bool.or_eq_true] at eq
  rcases eq with row|other
  · exact layer_hit vs ok l h row
  · cases e with
    | none => simp [rescue] at other
    | some t =>
      by_cases lo_ : lo ≤ t
      · simp only [rescue,if_pos lo_,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq] at other
        have eq : q=t := by omega
        exact eq ▸ backup t rfl
      · simp [rescue,lo_] at other
end PrimeFourthCover.Seven
