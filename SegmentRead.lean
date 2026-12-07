import SegmentedNetwork
open private PrimeFourthUniversal.Cross.Net.floor_eq from NetworkRead
open private PrimeFourthUniversal.Cross.Top.sliced_bit from TopUnion
namespace PrimeFourthUniversal.Cross.Net.Segment
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide Code

def Describes (K M L R r w : ℕ) := ∀ i,w.testBit i =
    (decide (i<Project.width M R r-Project.width M L r) &&
    (whole FullCountInput.inputs.reverse K).testBit (M*(Project.width M L r+i)+r))

theorem describes {K M L R r : ℕ} {ops : List (List (Option Op))} {space win : Layer}
    (mp : 0<M) (rp : r<M) (trace : Works K M FullCountInput.inputs ops root root space win)
    (box : select win (K*M+r)=(Project.width M L r,Project.width M R r-Project.width M L r)) :
    Describes K M L R r (run ops (K*M+r)) := by
  have h:=trace [1] [] (initial K M mp)
  rw [List.append_nil] at h
  intro i
  let off:=Project.width M L r
  have e:=(h (K*M+r) (off+i)).2
  change pull (select win (K*M+r)) (run ops (K*M+r)) (off+i)=
    (test (select win (K*M+r)) (off+i) && model K M FullCountInput.inputs.reverse (K*M+r) (off+i)) at e
  rw [box] at e
  have idx : K*M+r < (K+1)*M := by rw [Nat.add_mul,Nat.one_mul];omega
  have dv : (K*M+r)/M=K := by rw [Nat.add_comm,Nat.mul_comm K,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rp,Nat.zero_add]
  have md : (K*M+r)%M=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt rp]
  simpa [pull,test,off,model,idx,dv,md] using e

theorem fits {K M L R r w : ℕ} (s : Describes K M L R r w) : w < 2^(Project.width M R r-Project.width M L r) := by
  have eq : capWord w (Project.width M R r-Project.width M L r)=w := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i<Project.width M R r-Project.width M L r
    · simp [cap_bit,inside]
    · simp [cap_bit,inside,s i]
  rw [←eq]
  exact cap_fit _ _

theorem compare_bits {M j k L R len t i a b : ℕ} (mp : 0<M) (jp : 0<j) (kp : 0<k) (tr : t<M)
    (sa : Describes j M L R ((L+t)%M) a) (sb : Describes k M L R ((L+t)%M) b)
    (ej : certified j R) (ek : certified k R) (bj : Compact.base j≤L) (bk : Compact.base k≤L)
    (bound : L+len≤R) (fit : M*i+t<len) :
    (unionWord a b).testBit i=(Top.bothAt j k R L len).testBit (M*i+t) := by
  let r:=(L+t)%M
  have rp : r<M := Nat.mod_lt _ mp
  have id : M*(Project.width M L r+i)+r=L+(M*i+t) := by
    have z:=PrimeFourthUniversal.Cross.Net.floor_eq (L:=L) mp tr
    have rr:=Nat.mod_add_div (L+t) M
    rw [Nat.mul_add,z];dsimp [r] at *;omega
  have within : Project.width M L r+i < Project.width M R r := (Project.width_iff mp rp).mpr (by omega)
  have room : i < Project.width M R r-Project.width M L r := by omega
  simp only [Top.bothAt,cap_bit,decide_eq_true fit,Bool.and_true,unionWord_eq,Nat.testBit_or]
  rw [sa i,sb i]
  change ((decide (i<Project.width M R r-Project.width M L r) && _) || _) = _
  simp only [decide_eq_true room,Bool.true_and]
  rw [PrimeFourthUniversal.Cross.Top.sliced_bit jp bj bound fit ej,PrimeFourthUniversal.Cross.Top.sliced_bit kp bk bound fit ek,FullCountInput.same]
  simp only [show i<Project.width M R ((L+t)%M)-Project.width M L ((L+t)%M) from room,decide_true,Bool.true_and,←id,r]

end PrimeFourthUniversal.Cross.Net.Segment

