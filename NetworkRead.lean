import NetworkSemantics
open private PrimeFourthUniversal.Cross.Top.sliced_bit from TopUnion
namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthChunks PrimeFourthBand PrimeFourthCover.Moving PrimeFourthWindows

def finalWin (fs : List Frame) := fs.foldl (fun _ f => f.2.2) root
def finalSpace (fs : List Frame) := fs.foldl (fun _ f => f.2.1) root
private theorem chain {fs : List Frame} {xs : List ℕ} {raw : ℕ→ℕ→Bool} {space win : Layer}
    (initial : Enc xs raw space win) (ok : auditAll fs space win=true) :
    Enc ((fs.foldl (fun (a : List ℕ×Layer) f => (next f.1 f.2.2 a.2 a.1,f.2.2)) (xs,win)).1)
      ((fs.map Prod.fst).foldl (fun a cs=>rawNext cs a) raw)
      (fs.foldl (fun _ f=>f.2.1) space) (fs.foldl (fun _ f=>f.2.2) win) := by
  induction fs generalizing xs raw space win with
  | nil => exact initial
  | cons f fs ih =>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp ok
    exact ih (advance initial first) rest

theorem notes_edges (K M L R r : ℕ) (ds : List ℕ) :
    (notes K M L R r ds).map Prod.fst=ds.map (circuit K M) := by
  have strip (fs : List (ℕ×Circuit×Layer)) (s : Layer) :
      ((plan K M (terminal K M L R r) fs s).2.map Prod.fst)=fs.map (fun f=>f.2.1) := by
    induction fs generalizing s with
    | nil => rfl
    | cons f fs ih => simp only [plan,List.map_cons,ih]
  rw [notes,strip]
  generalize root=a
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih => simp only [spaces,List.map_cons,ih]

theorem output_model (K M L R r : ℕ) (ds : List ℕ) (mp : 0<M) (rp : r<M)
    (ok : auditAll (notes K M L R r ds) root root=true)
    (box : select (finalWin (notes K M L R r ds)) (K*M+r)=(Project.width M L r,Project.width M R r-Project.width M L r))
    (i : ℕ) (fit : Project.width M L r+i < Project.width M R r) :
    (output K M L R r ds).testBit i=(whole ds.reverse K).testBit (M*(Project.width M L r+i)+r) := by
  let fs:=notes K M L R r ds
  have h:=chain (fs:=fs) (initial K M mp) ok
  have fold (as bs : List ℕ) : ((as.map (circuit K M)).foldl (fun a cs=>rawNext cs a) (model K M bs))=model K M (as.reverse++bs) := by
    induction as generalizing bs with
    | nil => rfl
    | cons d as ih =>
      simp only [List.map_cons,List.foldl_cons,circuit_model K M d mp,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
  have collapsed : ((fs.map Prod.fst).foldl (fun a cs=>rawNext cs a) (model K M []))=model K M ds.reverse := by rw [notes_edges,fold,List.append_nil]
  rw [collapsed] at h
  let off:=Project.width M L r
  have e:=(h (K*M+r) (off+i)).2
  change pull (select (finalWin fs) (K*M+r)) (output K M L R r ds) (off+i)=
    (test (select (finalWin fs) (K*M+r)) (off+i) && model K M ds.reverse (K*M+r) (off+i)) at e
  rw [box] at e
  have idx : K*M+r < (K+1)*M := by rw [Nat.add_mul,Nat.one_mul];omega
  have dv : (K*M+r)/M=K := by rw [Nat.add_comm,Nat.mul_comm K,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rp,Nat.zero_add]
  have md : (K*M+r)%M=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt rp]
  have inside : off≤off+i ∧ off+i<off+(Project.width M R r-off) := by dsimp [off] at *;omega
  simpa only [off,pull,test,Nat.add_sub_cancel_left,decide_eq_true inside,decide_eq_true inside.1,Bool.true_and,model,if_pos idx,dv,md] using e

def Certified (K M L R r : ℕ) :=
  let fs:=notes K M L R r FullCountInput.inputs
  auditAll fs root root=true ∧ select (finalWin fs) (K*M+r)=(Project.width M L r,Project.width M R r-Project.width M L r)
instance (K M L R r : ℕ) : Decidable (Certified K M L R r) := by unfold Certified;infer_instance

private theorem floor_eq {M L t : ℕ} (mp : 0<M) (lt_ : t<M) :
    Project.width M L ((L+t)%M)=(L+t)/M := by
  let r:=(L+t)%M
  let a:=(L+t)/M
  have rp : r<M := Nat.mod_lt _ mp
  have decomp : r+M*a=L+t := Nat.mod_add_div _ _
  change Project.width M L r=a
  apply le_antisymm
  · by_contra! ne
    have z:=(Project.width_iff mp rp).mp ne
    omega
  · by_contra! ne
    have z : ¬M*(Project.width M L r)+r<L := by
      intro bad;exact Nat.lt_irrefl _ ((Project.width_iff mp rp).mpr bad)
    have e:=Nat.mul_le_mul_left M (show Project.width M L r+1≤a by exact ne)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega

theorem projected_bit {M j k L R len t i : ℕ} (mp : 0<M) (jp : 0<j) (kp : 0<k) (tr : t<M)
    (cj : Certified j M L R ((L+t)%M)) (ck : Certified k M L R ((L+t)%M))
    (ej : certified j R) (ek : certified k R) (bj : Compact.base j≤L) (bk : Compact.base k≤L)
    (bound : L+len≤R) (fit : M*i+t<len) :
    (residueWord M j k L R t).testBit i=(Top.bothAt j k R L len).testBit (M*i+t) := by
  let r:=(L+t)%M
  have rp : r<M := Nat.mod_lt _ mp
  have id : M*(Project.width M L r+i)+r=L+(M*i+t) := by
    have z:=floor_eq (L:=L) mp tr
    have rr:=Nat.mod_add_div (L+t) M
    rw [Nat.mul_add,z];dsimp [r] at *;omega
  have within : Project.width M L r+i < Project.width M R r := (Project.width_iff mp rp).mpr (by omega)
  simp only [residueWord,Top.bothAt,cap_bit,decide_eq_true fit,Bool.and_true,unionWord_eq,Nat.testBit_or]
  rw [output_model _ _ _ _ _ _ mp rp cj.1 cj.2 _ within,output_model _ _ _ _ _ _ mp rp ck.1 ck.2 _ within,
    PrimeFourthUniversal.Cross.Top.sliced_bit jp bj bound fit ej,PrimeFourthUniversal.Cross.Top.sliced_bit kp bk bound fit ek,FullCountInput.same,id]
end PrimeFourthUniversal.Cross.Net
