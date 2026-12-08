import SharpRunFrequency
namespace MinkowskiSeparation.RunGrowth.Continuant

def lateBlock (t b:ℕ):List ℕ:=(8*t+b)::extremalRuns (10*t)
theorem pattern_values (n:ℕ):(extremalRuns n).sum=3*n ∧ repeats (extremalRuns n)=0:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change 1+(2+(extremalRuns n).sum)=3*(n+1) ∧ 0+(0+repeats (extremalRuns n))=0
    omega

theorem block_values {t b:ℕ} (rp:3≤8*t+b):
    (lateBlock t b).sum=38*t+b ∧ repeats (lateBlock t b)=2*(8*t+b)-5:=by
  obtain ⟨w,r⟩:=pattern_values (10*t)
  change 8*t+b+(extremalRuns (10*t)).sum=_ ∧ (8*t+b-2+(8*t+b-3))+repeats (extremalRuns (10*t))=_
  omega

theorem lambda_ten:lambda^10 ≤ (2:ℝ)^19:=by
  have sq:=Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hi:lambda ≤ (373206/100000:ℝ):=by unfold lambda;nlinarith only [sq,Real.sqrt_nonneg 3]
  have lp:0 ≤ lambda:=by unfold lambda;positivity
  exact (pow_le_pow_left₀ lp hi 10).trans (by norm_num)

theorem block_denom {t b:ℕ} (rp:3≤8*t+b) (cap:4*(8*t+b+1)^2≤2^b):
    (den (lateBlock t b)).1^2≤2^(lateBlock t b).sum:=by
  let r:=8*t+b
  let s:=extremalRuns (10*t)
  have pos:=extremal_positive (10*t)
  have ord:((den s).2:ℝ) ≤ (den s).1:=by exact_mod_cast order s pos
  have mx:((den (lateBlock t b)).1:ℝ) ≤ ((r:ℝ)+1)*(2*lambda^(10*t)):=by
    change (((r*(den s).1+(den s).2:ℕ):ℝ))≤_
    push_cast
    calc
      _ ≤ ((r:ℝ)+1)*(den s).1:=by linarith only [ord]
      _ ≤ _:=mul_le_mul_of_nonneg_left (extremal_upper _).1 (by positivity)
  have pow_:=pow_le_pow_left₀ (show 0≤((den (lateBlock t b)).1:ℝ) by positivity) mx 2
  have lp:0≤lambda:=by unfold lambda;positivity
  have big:(lambda^(10*t))^2≤(2:ℝ)^(38*t):=by
    have q:=pow_le_pow_left₀ (pow_nonneg lp 10) lambda_ten (2*t)
    simpa only [←pow_mul,show 10*t*2=10*(2*t) by omega,show 19*(2*t)=38*t by omega] using q
  have cap':4*((r:ℝ)+1)^2≤(2:ℝ)^b:=by exact_mod_cast cap
  have product:=mul_le_mul cap' big (sq_nonneg _) (by positivity)
  rw [(block_values rp).1,pow_add]
  have res:((den (lateBlock t b)).1:ℝ)^2≤(2:ℝ)^(38*t)*(2:ℝ)^b:=by nlinarith only [pow_,product]
  exact_mod_cast res

def copies (B:List ℕ):ℕ→List ℕ
  | 0=>[]
  | n+1=>B++copies B n
private theorem den_append (B c:List ℕ) (pos:∀r∈c,0<r):
    (den (B++c)).1≤(den B).1*(den c).1 ∧ (den (B++c)).2≤(den B).2*(den c).1:=by
  induction B with
  | nil=>simpa [den] using And.intro (le_refl (den c).1) (order c pos)
  | cons r B ih=>
    simp only [List.cons_append,den]
    exact ⟨by simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.add_le_add (Nat.mul_le_mul_left r ih.1) ih.2,ih.1⟩

theorem periodic_bound {B:List ℕ} (pos:∀r∈B,0<r) (cap:(den B).1^2≤2^B.sum) (n:ℕ):
    (den (copies B n)).1^2≤2^(copies B n).sum ∧ (∀r∈copies B n,0<r):=by
  induction n with
  | zero=>simp [copies,den]
  | succ n ih=>
    have cmp:=Nat.pow_le_pow_left (den_append B (copies B n) ih.2).1 2
    rw [Nat.mul_pow] at cmp
    refine ⟨?_,?_⟩
    · simpa only [copies,List.sum_append,pow_add] using cmp.trans (Nat.mul_le_mul cap ih.1)
    · intro r h
      rcases List.mem_append.mp h with l|l
      · exact pos _ l
      · exact ih.2 _ l

theorem copy_stats (B:List ℕ) (n:ℕ):(copies B n).sum=n*B.sum ∧ repeats (copies B n)=n*repeats B:=by
  induction n with
  | zero=>simp [copies,repeats]
  | succ n ih=>
    obtain ⟨s,t⟩:=ih
    simp only [copies,List.sum_append,List.map_append,repeats] at *
    rw [s,t,Nat.succ_mul,Nat.succ_mul]
    omega

theorem near_example (n:ℕ):
    let w:=copies (lateBlock 100000 42) n
    (den w).1^2≤2^w.sum ∧ w.sum=3800042*n ∧ repeats w=1600079*n:=by
  let B:=lateBlock 100000 42
  have r:3≤8*100000+42:=by decide
  have p:∀v∈B,0<v:=by
    intro v h
    change v∈(8*100000+42)::extremalRuns (10*100000) at h
    rcases List.mem_cons.mp h with h|h
    · omega
    · exact extremal_positive _ _ h
  have bound:=(periodic_bound p (block_denom r (by decide)) n).1
  obtain ⟨bs,br⟩:=block_values r
  obtain ⟨ls,lr⟩:=copy_stats B n
  change B.sum=3800042 at bs
  change repeats B=1600079 at br
  rw [bs] at ls;rw [br] at lr
  exact ⟨bound,ls.trans (Nat.mul_comm ..),lr.trans (Nat.mul_comm ..)⟩

#print axioms block_denom
#print axioms periodic_bound
#print axioms near_example
end MinkowskiSeparation.RunGrowth.Continuant

