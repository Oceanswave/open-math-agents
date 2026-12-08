import ChristoffelWords
import ContactReturnMatrix
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open MinkowskiSeparation.Jump

theorem assoc_word (u v w:Word) : (u.merge v).merge w=u.merge (v.merge w) := by
  cases u;cases v;cases w;unfold Word.merge;congr 1 <;> ring

theorem unit_left (u:Word) : Jump.unit.merge u=u := by
  cases u;simp [Jump.unit,Word.merge]
theorem unit_right (u:Word) : u.merge Jump.unit=u := by
  cases u;simp [Jump.unit,Word.merge]

def matrixWord : List Bool → Word
  | []=>Jump.unit
  | head::tail=>(if head then rbit else lbit).merge (matrixWord tail)

theorem append_matrix (x y:List Bool) : matrixWord (x++y)=(matrixWord x).merge (matrixWord y) := by
  induction x with
  | nil=>simp [matrixWord,unit_left]
  | cons a x ih=>simp only [List.cons_append,matrixWord,ih,assoc_word]

def trace (w:Word) : ℤ:=(w.a:ℤ)+w.d
def determinant (w:Word) : ℤ:=(w.a:ℤ)*w.d-(w.b:ℤ)*w.c

theorem determinant_merge (u v:Word) : determinant (u.merge v)=determinant u*determinant v := by
  unfold determinant Word.merge;push_cast;ring

theorem determinant_one (w:List Bool) : determinant (matrixWord w)=1 := by
  induction w with
  | nil=>decide
  | cons b w ih=>
    rw [matrixWord,determinant_merge,ih,mul_one]
    cases b <;> decide

theorem trace_conjugate (u v:Word) : trace (u.merge v)=trace (v.merge u) := by
  unfold trace Word.merge;push_cast;ring

theorem double_trace (u v:Word) :
    trace (u.merge (u.merge v))=trace u*trace (u.merge v)-determinant u*trace v := by
  unfold trace determinant Word.merge;push_cast;ring

theorem mediant_traces {a b:ℤ} {m n:ℕ} (det:a*n-b*m=1) (mp:0 < m) (np:0 < n) :
    let A:=matrixWord (word a m)
    let B:=matrixWord (word b n)
    let C:=matrixWord (word (a+b) (m+n))
    C=B.merge A ∧ trace (B.merge C)=trace B*trace C-trace A ∧
      trace (C.merge A)=trace A*trace C-trace B := by
  dsimp only
  let A:=matrixWord (word a m)
  let B:=matrixWord (word b n)
  rw [word_mediant det mp np,append_matrix]
  change B.merge A=B.merge A ∧ _ ∧ _
  have dA:determinant A=1:=determinant_one _
  have dB:determinant B=1:=determinant_one _
  refine ⟨rfl,?_,?_⟩
  · change trace (B.merge (B.merge A))=_
    rw [double_trace,dB,one_mul]
  · change trace ((B.merge A).merge A)=trace A*trace (B.merge A)-trace B
    rw [trace_conjugate (B.merge A) A,←assoc_word,trace_conjugate (A.merge B) A,
      double_trace,dA,one_mul,trace_conjugate A B]

theorem reversed_matrix (w:List Bool) :
    let M:=matrixWord w
    let R:=matrixWord w.reverse
    R.a=M.d ∧ R.b=M.b ∧ R.c=M.c ∧ R.d=M.a := by
  induction w with
  | nil=>decide
  | cons b w ih=>
    dsimp only at ih ⊢
    obtain ⟨a,b',c,d⟩:=ih
    rw [List.reverse_cons,append_matrix]
    cases b <;> simp [matrixWord,Jump.unit,Word.merge,lbit,rbit,a,b',c,d,Nat.add_comm]

theorem centered_trace (v:List Bool) (pal:v.reverse=v) :
    trace (matrixWord (true::v++[false]))=trace (matrixWord (false::v++[true])) := by
  have diag:=(reversed_matrix v).1
  rw [pal] at diag
  simp [matrixWord,append_matrix,Jump.unit,trace,Word.merge,lbit,rbit,diag]
  ring

theorem initial_traces :
    trace (matrixWord (word 1 5))=6 ∧ trace (matrixWord (word 1 6))=7 ∧
      trace (matrixWord (word 2 11))=40 := by decide +kernel

#print axioms determinant_one
#print axioms mediant_traces
#print axioms reversed_matrix
#print axioms centered_trace
#print axioms initial_traces
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel

