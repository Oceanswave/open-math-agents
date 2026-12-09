import SiblingShapeTable
namespace MinkowskiSeparation.CenterGrowth.Sibling
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

structure Span where
  la:ℤ
  ua:ℤ
  lb:ℤ
  ub:ℤ

def Span.back (w:Span):Span:=
  ⟨max 0 (max (w.la-w.ub) (w.lb-w.ua)),max (w.ua-w.lb) (w.ub-w.la),min w.la w.lb,min w.ua w.ub⟩
def Span.weight (w:Span) (k:ℕ):ℤ:=max (5*2^k*w.la*w.lb) (2*2^k*(max w.la w.lb)^2)
def Span.history (w:Span) : ℕ→ℕ→ℤ
  | 0,k=>w.weight k
  | h+1,k=>max (w.weight k) (w.back.history h (k+1))
def initial (i:ℕ):Span:=⟨i,(i:ℤ)+1,4096-(i:ℤ)-1,4096-(i:ℤ)⟩
def budget (i:ℕ):ℤ:=max (5*4096*(4096-(i:ℤ)-1)) ((initial i).history 5 1)
def cost (i:ℕ):Bool:=decide (100*5*4096^2*(caps[i/64]!:ℤ)≤199*16384*budget i)

private def batch (j:ℕ):Bool:=(List.range 64).all (fun k=>cost (64*j+k))
private theorem batches:∀j:Fin 64,batch j.val=true:=by decide +kernel

theorem cost_valid (i:ℕ) (I:i<4096):
    100*5*4096^2*(caps[i/64]!:ℤ)≤199*16384*budget i:=by
  have C:=batches ⟨i/64,by omega⟩
  rw [batch,List.all_eq_true] at C
  have Y:=C (i%64) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rw [show 64*(i/64)+i%64=i by omega] at Y
  exact of_decide_eq_true Y

def Span.Holds (w:Span) (u v:ℝ):Prop:=
    0≤w.la ∧ 0≤w.lb ∧ (w.la:ℝ)≤u ∧ u≤w.ua ∧ (w.lb:ℝ)≤v ∧ v≤w.ub

theorem Span.back_holds {w:Span} {u v:ℝ} (H:w.Holds u v):
    w.back.Holds (|u-v|) (min u v):=by
  obtain ⟨a,b,l,r,L,R⟩:=H
  dsimp only [Span.Holds,Span.back]
  push_cast
  refine ⟨le_max_left _ _,le_min a b,max_le (abs_nonneg _) (max_le ?_ ?_),?_,min_le_min l L,min_le_min r R⟩
  · exact (sub_le_sub l R).trans (le_abs_self _)
  · exact (sub_le_sub L r).trans (by simpa only [abs_sub_comm] using le_abs_self (v-u))
  · rw [abs_le]
    exact ⟨by linarith only [le_max_right ((w.ua:ℝ)-w.lb) ((w.ub:ℝ)-w.la),l,R],
       (sub_le_sub r L).trans (le_max_left _ _)⟩

theorem Span.weight_bound {w:Span} {u v B:ℝ} (H:w.Holds u v) (k:ℕ)
    (A:5*(2:ℝ)^k*u*v≤B) (D:2*(2:ℝ)^k*(max u v)^2≤B):((w.weight k:ℤ):ℝ)≤B:=by
  obtain ⟨a,b,l,r,L,R⟩:=H
  have al:0≤(w.la:ℝ):=by exact_mod_cast a
  have bl:0≤(w.lb:ℝ):=by exact_mod_cast b
  dsimp only [Span.weight]
  push_cast
  apply max_le
  · have M:=mul_le_mul l L bl (al.trans l)
    nlinarith only [mul_le_mul_of_nonneg_left M (show 0≤5*(2:ℝ)^k by positivity),A]
  · have M:=max_le_max l L
    have Q:=mul_self_le_mul_self (al.trans (le_max_left _ _)) M
    nlinarith only [mul_le_mul_of_nonneg_left Q (show 0≤2*(2:ℝ)^k by positivity),D]
#print axioms cost_valid
#print axioms Span.back_holds
#print axioms Span.weight_bound
end MinkowskiSeparation.CenterGrowth.Sibling
