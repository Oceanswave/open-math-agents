import RunGrowthPotential
import SeparationMesh
namespace MinkowskiSeparation.RunGrowth
open MinkowskiLocalSlopes.Mesh
/-- The list gives the run lengths starting at the low-order end of the word. -/
def index : Bool → List ℕ → ℕ
  | _,[]=>0
  | bit,r::rs=>index (!bit) rs*2^r+(if bit then 2^r-1 else 0)

private theorem zeros (n i r:ℕ) :
    (mesh (n+r) (i*2^r)).b=(mesh n i).b ∧
    (mesh (n+r) (i*2^r)).d=r*(mesh n i).b+(mesh n i).d:=by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [show i*2^(r+1)=2*(i*2^r) by rw [pow_succ];ring,show n+(r+1)=n+r+1 by omega,mesh_left]
    simp only [Box.left,ih.1,ih.2,Nat.add_mul,Nat.one_mul]
    constructor <;> first | trivial | ring | omega

private theorem ones (n i r:ℕ) :
    (mesh (n+r) (i*2^r+(2^r-1))).b=r*(mesh n i).d+(mesh n i).b ∧
    (mesh (n+r) (i*2^r+(2^r-1))).d=(mesh n i).d:=by
  induction r with
  | zero=>simp
  | succ r ih=>
    have pos:0<(2:ℕ)^r:=by positivity
    have split_id : i*2^(r+1)+(2^(r+1)-1)=2*(i*2^r+(2^r-1))+1:=by
      rw [pow_succ,←Nat.mul_assoc];omega
    rw [split_id,show n+(r+1)=n+r+1 by omega,mesh_right]
    simp only [Box.right,ih.1,ih.2,Nat.add_mul,Nat.one_mul]
    constructor <;> first | trivial | ring | omega

theorem endpoints (rs:List ℕ) (bit:Bool) :
    (mesh rs.sum (index bit rs)).b=(if bit then (den rs).1 else (den rs).2) ∧
    (mesh rs.sum (index bit rs)).d=(if bit then (den rs).2 else (den rs).1):=by
  induction rs generalizing bit with
  | nil=>cases bit <;> decide
  | cons r rs ih=>
    rw [List.sum_cons,Nat.add_comm r rs.sum]
    cases bit with
    | false=>
      obtain ⟨b,d⟩:=ih true
      obtain ⟨l,h⟩:=zeros rs.sum (index true rs) r
      simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false] at b d
      simpa [index,den,b,d] using And.intro l h
    | true=>
      obtain ⟨b,d⟩:=ih false
      obtain ⟨l,h⟩:=ones rs.sum (index false rs) r
      simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false] at b d
      simpa [index,den,b,d] using And.intro l h

theorem maximum (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r) :
    max (mesh rs.sum (index bit rs)).b (mesh rs.sum (index bit rs)).d=(den rs).1:=by
  obtain ⟨a,b⟩:=endpoints rs bit
  rw [a,b]
  cases bit <;> simpa using (order rs pos)
#print axioms endpoints
end MinkowskiSeparation.RunGrowth

