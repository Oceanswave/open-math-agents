import WideRows
namespace FourthKernel.Moments
open PrimeFourthFields PrimeFourthWide

def laneMoment : List ℕ→ℕ
  | []=>0
  | _::v=>v.sum+laneMoment v

theorem pack_moment_congruence (q:ℕ) (v:List ℕ):
    pack (q+1) v ≡ v.sum+q*laneMoment v [MOD q^2]:=by
  induction v with
  | nil=>rfl
  | cons a v ih=>
    have h: (q+1)*(v.sum+q*laneMoment v)+a =
      a+v.sum+q*(v.sum+laneMoment v)+laneMoment v*(q^2):=by ring
    have z:=((Nat.ModEq.refl (q+1)).mul ih).add_right a
    rw [h] at z
    exact z.trans ((Nat.add_mul_modulus_modEq_iff).mpr (Nat.ModEq.refl _))

theorem extract_lane_moment {q:ℕ} {v:List ℕ} (small:v.sum<q) (fit:laneMoment v<q):
    (pack (q+1) v%(q^2))/q=laneMoment v:=by
  have qp:0<q:=Nat.zero_lt_of_lt small
  have bounded:v.sum+q*laneMoment v<q^2:=calc
    _ < q+q*laneMoment v:=Nat.add_lt_add_right small _
    _ = q*(laneMoment v+1):=by ring
    _ ≤ q*q:=Nat.mul_le_mul_left _ fit
    _ = q^2:=by ring
  have c:=pack_moment_congruence q v
  change pack (q+1) v%(q^2)=(v.sum+q*laneMoment v)%(q^2) at c
  rw [c,Nat.mod_eq_of_lt bounded,Nat.add_mul_div_left _ _ qp,Nat.div_eq_of_lt small,zero_add]

def linearWeight (g:ℕ→ℕ) : ℕ→List ℕ→ℕ
  | _,[]=>0
  | n,a::as=>a*g n+linearWeight g (n+1) as

def groupLanes (v:List ℕ):List ℕ:=(pairs v).map (fun (a,b)=>a+b)

theorem group_weight (g:ℕ→ℕ) (v:List ℕ) (n:ℕ):
    linearWeight (fun k=>g (k/2)) (2*n) v=linearWeight g n (groupLanes v):=by
  induction v using pairs.induct generalizing n with
  | case1=>rfl
  | case2 a=>simp [linearWeight,groupLanes,pairs]
  | case3 a b l ih=>
    simp only [linearWeight,groupLanes,pairs,List.map_cons]
    rw [show (2*n+1+1)=2*(n+1) by omega,ih (n+1)]
    simp only [show 2*n/2=n by omega,show (2*n+1)/2=n by omega,groupLanes]
    ring

theorem weight_id (v:List ℕ) (n:ℕ):linearWeight id n v=n*v.sum+laneMoment v:=by
  induction v generalizing n with
  | nil=>simp [linearWeight,laneMoment]
  | cons a v ih=>simp only [linearWeight,id_eq,ih,List.sum_cons,laneMoment];ring

#print axioms pack_moment_congruence
#print axioms extract_lane_moment
#print axioms group_weight
end FourthKernel.Moments

