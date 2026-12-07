import CacheRules
namespace MinkowskiMidpoints.Batch.Cached
deriving instance DecidableEq for JMat
structure Segment where
  width : ℕ
  bits : ℕ
  matrix : JMat
  deriving DecidableEq

def Segment.merge (a b : Segment) : Segment :=
  ⟨a.width+b.width,(a.bits <<< b.width)+b.bits,a.matrix.comp b.matrix⟩

def Segment.Valid (s : Segment) := ∃ p : JPath,p.size=s.width ∧ p.idx=s.bits ∧ p.mat=s.matrix

theorem Segment.local_valid {s : Segment} (ht : 0<s.width ∧ s.bits<2^s.width ∧ quick 10 s.width s.bits=s.matrix) : s.Valid := by
  obtain ⟨a,b⟩:=pathOf_data _ _ ht.1 ht.2.1
  exact ⟨_,a,b,(quick_eq 10 _ _).symm.trans ht.2.2⟩

theorem Segment.merged {u v w : Segment} (a : u.Valid) (b : v.Valid) (eq : u.merge v=w) : w.Valid := by
  obtain ⟨p,sz,ix,ma⟩:=a
  obtain ⟨q,ts,xi,am⟩:=b
  subst w
  exact ⟨p.join q,by simp only [JPath.size,sz,ts,merge],by simp only [JPath.idx,ix,xi,ts,merge,Nat.shiftLeft_eq],
    by simp only [JPath.mat,ma,am,merge]⟩

theorem segment_row {n : ℕ} {s : Segment} {v w : Residual} (one : rowsR n=[v]) (segment : s.Valid)
    (yes : safe s.width s.bits v=true) (eq : s.matrix.act s.width s.bits v=w) : rowsR (n+s.width)=[w] := by
  obtain ⟨p,sz,ix,ma⟩:=segment
  obtain ⟨_,_,box⟩:=of_decide_eq_true yes
  have h:=jump_matrix n p v one (by rwa [sz,ix])
  rw [sz,ix,ma,eq] at h
  exact h
end MinkowskiMidpoints.Batch.Cached

