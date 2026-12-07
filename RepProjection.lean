import LocalAssembly
open private PrimeFourthUniversal.Cross.Net.floor_eq from NetworkRead
namespace PrimeFourthUniversal.Cross.Net.Segment
open Finset PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide PrimeFourthChunks PrimeFourthBand
open scoped Classical

theorem card_model {w len : ℕ} {P : ℕ→Prop} (fit : w<2^len) (size : len<4294967295)
    (matches_ : ∀ i<len,w.testBit i=true ↔ P i) :
    ((range len).filter P).card=ones len w := by
  have eq : (range len).filter P=bits w := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,mem_bits]
    constructor
    · rintro ⟨hi,h⟩;exact (matches_ i hi).mpr h
    · intro lit
      have inside_ : i<len := by
        by_contra! out
        have zero:=Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) out))
        rw [zero] at lit
        contradiction
      exact ⟨inside_,(matches_ i inside_).mp lit⟩
  rw [eq,card_bits,ones_eq _ _ fit size]

theorem pair_rep {Q j k r : ℕ} (lt : r<240) (lim : 240*Q+r≤340250525752)
    (opts : options r=[(j,0),(k,0)]) :
    OMA.S_oeis_a121571.Rep (240*Q+r) ↔
      (whole FullCountInput.inputs.reverse j).testBit Q=true ∨ (whole FullCountInput.inputs.reverse k).testBit Q=true := by
  rw [option_whole lt lim,opts,FullCountInput.same]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨t,h,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,yes⟩
    · exact Or.inl (by simpa using yes)
    · exact Or.inr (by simpa using yes)
  · rintro (yes|yes)
    · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using yes⟩
    · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using yes⟩

theorem class_count {L R M t j k r a b len : ℕ} (mp : 0<M) (tr : t<M)
    (sa : Describes j M L R ((L+t)%M) a) (sb : Describes k M L R ((L+t)%M) b)
    (lenEq : Project.width M R ((L+t)%M)-Project.width M L ((L+t)%M)=len)
    (bounds : ∀ i<len,240*(L+(M*i+t))+r≤340250525752) (rp : r<240)
    (opts : options r=[(j,0),(k,0)]) (size : len<4294967295) :
    ((range len).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(L+(M*i+t))+r))).card=ones len (unionWord a b) := by
  have fit : unionWord a b<2^len := by
    rw [unionWord_eq,←lenEq];exact Nat.or_lt_two_pow (fits sa) (fits sb)
  apply card_model fit size
  intro i hi
  have hz:=PrimeFourthUniversal.Cross.Net.floor_eq (L:=L) mp tr
  have value:=Nat.mod_add_div (L+t) M
  have id : M*(Project.width M L ((L+t)%M)+i)+(L+t)%M=L+(M*i+t) := by rw [Nat.mul_add,hz];omega
  rw [unionWord_eq,Nat.testBit_or,sa i,sb i,lenEq,decide_eq_true hi,Bool.true_and,id,Bool.or_eq_true,pair_rep rp (bounds i hi) opts]
  simp

end PrimeFourthUniversal.Cross.Net.Segment
