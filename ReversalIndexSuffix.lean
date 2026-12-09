import AngularFirstReversal
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

noncomputable def decodeSuffix:ℕ→ℝ→ℝ→ℕ
  | 0,_,_=>0
  | n+1,x,y=>if x<y then 2*decodeSuffix n x (y-x) else 2*decodeSuffix n (x-y) y+1

theorem suffix_scale (n:ℕ) (x y r:ℝ) (pos:0<r):
    decodeSuffix n (r*x) (r*y)=decodeSuffix n x y:=by
  induction n generalizing x y with
  | zero=>rfl
  | succ n ih=>simp only [decodeSuffix,mul_lt_mul_iff_right₀ pos,←mul_sub,ih]

theorem mod_digit (i n e:ℕ) (small:e<2):
    (2*i+e)%2^(n+1)=2*(i%2^n)+e:=by
  let m:=2^n
  have quo:=Nat.mod_add_div i m
  have bounded:=Nat.mod_lt i (Nat.two_pow_pos n)
  have same:2*i+e=(2*(i%m)+e)+(2*m)*(i/m):=by linarith only [quo]
  change (2*i+e)%(2^(n+1))=2*(i%m)+e
  rw [pow_succ',same,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  dsimp [m];omega

theorem decoded_index (n d i:ℕ) (room:n≤d):
    decodeSuffix n (den d i) (den d (i+1))=i%2^n:=by
  induction n generalizing d i with
  | zero=>simp [decodeSuffix,Nat.mod_one]
  | succ n ih=>
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    let j:=i/2
    have A:0<(den d j:ℝ):=by exact_mod_cast positive d j
    have B:0<(den d (j+1):ℝ):=by exact_mod_cast positive d (j+1)
    have ev (k:ℕ):den (d+1) (2*k)=den d k:=by simp [den,even_vertex]
    have odd:den (d+1) (2*j+1)=den d j+den d (j+1):=by simp [den,odd_vertex,add]
    have old:=ih d j (by omega)
    obtain h|h:=Nat.mod_two_eq_zero_or_one i
    · have eq:i=2*j:=by dsimp [j];omega
      rw [eq,ev,odd,Nat.cast_add,decodeSuffix,if_pos (by linarith only [B]),add_sub_cancel_left,old]
      simpa using (mod_digit j n 0 (by decide)).symm
    · have eq:i=2*j+1:=by dsimp [j];omega
      rw [eq,odd,show 2*j+1+1=2*(j+1) by omega,ev,Nat.cast_add,decodeSuffix,if_neg (by linarith only [A]),add_sub_cancel_right,old]
      exact (mod_digit j n 1 (by decide)).symm

def bitsNumber:List Bool→ℕ
  | []=>0
  | b::w=>2*bitsNumber w+if b then 1 else 0

def certifyBits (a b:ℚ):List Bool→SymbolicAncestor→SymbolicAncestor→Bool
  | [],_,_=>true
  | false::w,L,R=>decide (0<(R.older L).lo a b) && certifyBits a b w L (R.older L)
  | true::w,L,R=>decide (0<(L.older R).lo a b) && certifyBits a b w (L.older R) R

theorem bits_sound {a b:ℚ} {v:ℝ} (low:(a:ℝ)≤v) (hi:v≤b) (w:List Bool) (L R:SymbolicAncestor)
    (ok:certifyBits a b w L R=true):decodeSuffix w.length (L.eval v).u (R.eval v).u=bitsNumber w:=by
  have pos (X Y:SymbolicAncestor) (good:0<(X.older Y).lo a b): (Y.eval v).u<(X.eval v).u:=by
    have t:0<((X.older Y).eval v).u:=((by exact_mod_cast good): (0:ℝ)<(X.older Y).lo a b).trans_le (eval_bounds _ low hi).1
    rw [eval_older] at t
    exact sub_pos.mp t
  induction w generalizing L R with
  | nil=>rfl
  | cons bit w ih=>
    cases bit <;> obtain ⟨sign,tail⟩:=Bool.and_eq_true_iff.mp ok
    · have lt:=pos R L (of_decide_eq_true sign)
      have k:=ih L (R.older L) tail
      rw [eval_older] at k
      simp only [List.length_cons,decodeSuffix,if_pos lt,bitsNumber,Bool.false_eq_true,if_false,add_zero]
      exact congrArg (2*·) k
    · have gt:=pos L R (of_decide_eq_true sign)
      have k:=ih (L.older R) R tail
      rw [eval_older] at k
      simp only [List.length_cons,decodeSuffix,if_neg gt.not_gt,bitsNumber,if_true]
      exact congrArg (fun v=>2*v+1) k

theorem true_ratio (b h n:ℕ) (room:n≤5+b):
    decodeSuffix n (1-θ b h true) (θ b h true)=h%2^n:=by
  let x:ℝ:=den (5+b) h
  let y:ℝ:=den (5+b) (h+1)
  have X:0<x:=by dsimp [x,den];exact_mod_cast positive (5+b) h
  have Y:0<y:=by dsimp [y,den];exact_mod_cast positive (5+b) (h+1)
  have E:θ b h true=y/(x+y):=by
    simp only [θ,dden,qden,neighbor,if_true,anchor,level,show 5+(b+1)=5+b+1 by omega,show 2*h+2=2*(h+1) by omega,
      den,even_vertex,odd_vertex,add,Nat.cast_add,x,y]
  have P:0<x+y:=add_pos X Y
  have e1:1-θ b h true=(x+y)⁻¹*x:=by rw [E];field_simp;ring
  have e2:θ b h true=(x+y)⁻¹*y:=by rw [E];ring
  rw [e1,e2,suffix_scale _ _ _ _ (inv_pos.mpr P)]
  exact decoded_index n _ _ room
#print axioms decoded_index
#print axioms bits_sound
#print axioms true_ratio
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
