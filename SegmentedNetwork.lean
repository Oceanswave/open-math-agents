import EncodedMoves
import NetworkCount
open private PrimeFourthUniversal.Cross.Net.chain from NetworkRead
open private PrimeFourthUniversal.Cross.Net.Code.next_eq from EncodedMoves
namespace PrimeFourthUniversal.Cross.Net.Segment
open PrimeFourthChunks PrimeFourthWindows Code

def lastSpace (fs : List Frame) (prior : Layer) := fs.foldl (fun _ f=>f.2.1) prior
def lastWin (fs : List Frame) (prior : Layer) := fs.foldl (fun _ f=>f.2.2) prior
def generated (K M : ℕ) (ds : List ℕ) (space goal : Layer) :=
  (plan K M goal (spaces K M ds space) space).2

private theorem edges (K M : ℕ) (ds : List ℕ) (space goal : Layer) :
    (generated K M ds space goal).map Prod.fst=ds.map (circuit K M) := by
  have strip (fs : List (ℕ×Circuit×Layer)) (s : Layer) :
      ((plan K M goal fs s).2.map Prod.fst)=fs.map (fun f=>f.2.1) := by
    induction fs generalizing s with
    | nil => rfl
    | cons f fs ih => simp only [plan,List.map_cons,ih]
  rw [generated,strip]
  induction ds generalizing space with
  | nil => rfl
  | cons d ds ih => simp only [spaces,List.map_cons,ih]

def Works (K M : ℕ) (ds : List ℕ) (ops : List (List (Option Op))) (prior old after win : Layer) :=
  ∀ xs bs, Enc xs (model K M bs) prior old →
    Enc (ops.foldl step xs) (model K M (ds.reverse++bs)) after win

private theorem data_eq (ls : List Frame) (win : Layer) (xs : List ℕ) :
    (emit ls win).foldl step xs=(ls.foldl (fun (a : List ℕ×Layer) f =>
    (next f.1 f.2.2 a.2 a.1,f.2.2)) (xs,win)).1 := by
  induction ls generalizing win xs with
  | nil => rfl
  | cons f ls ih => simp only [emit,List.foldl_cons,PrimeFourthUniversal.Cross.Net.Code.next_eq,ih]

theorem certify (K M : ℕ) (mp : 0<M) (ds : List ℕ) (ops : List (List (Option Op))) (prior old after win : Layer)
    (fs : List Frame := generated K M ds prior win)
    (arrows : fs.map Prod.fst=ds.map (circuit K M)) (ok : auditAll fs prior old=true)
    (code : emit fs old=ops) (a : lastSpace fs prior=after) (b : lastWin fs old=win) :
    Works K M ds ops prior old after win := by
  intro xs bs h
  have lifted:=PrimeFourthUniversal.Cross.Net.chain (fs:=fs) h ok
  have fold (as bs : List ℕ) : ((as.map (circuit K M)).foldl (fun a cs=>rawNext cs a) (model K M bs))=model K M (as.reverse++bs) := by
    induction as generalizing bs with
    | nil => rfl
    | cons d as ih =>
      simp only [List.map_cons,List.foldl_cons,circuit_model K M d mp,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
  rw [arrows,fold] at lifted
  rw [←code,data_eq,←a,←b]
  exact lifted

theorem join {K M : ℕ} {a b : List ℕ} {u v : List (List (Option Op))} {p q r s t w : Layer}
    (one : Works K M a u p q r s) (two : Works K M b v r s t w) :
    Works K M (a++b) (u++v) p q t w := by
  intro xs bs h
  rw [List.foldl_append,List.reverse_append,List.append_assoc]
  exact two _ _ (one xs bs h)

theorem verify (K M : ℕ) (mp : 0<M) (ds : List ℕ) (ops : List (List (Option Op))) (prior old after win : Layer)
    (ok : auditAll (generated K M ds prior win) prior old=true)
    (code : (emit (generated K M ds prior win) old == ops)=true)
    (a : (lastSpace (generated K M ds prior win) prior == after)=true)
    (b : (lastWin (generated K M ds prior win) old == win)=true) :
    Works K M ds ops prior old after win :=
  certify K M mp ds ops prior old after win _ (edges ..) ok (beq_iff_eq.mp code) (beq_iff_eq.mp a) (beq_iff_eq.mp b)
end PrimeFourthUniversal.Cross.Net.Segment

