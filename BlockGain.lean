import LiveGrowth
namespace MinkowskiLocalSlopes.Mesh.Blocks
structure Mtx where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq
def Mtx.act (m : Mtx) (x : ℕ×ℕ) := (m.a*x.1+m.b*x.2,m.c*x.1+m.d*x.2)
def Mtx.goL (m : Mtx) : Mtx := ⟨m.a,m.b,m.a+m.c,m.b+m.d⟩
def Mtx.goR (m : Mtx) : Mtx := ⟨m.a+m.c,m.b+m.d,m.c,m.d⟩
def mat : ℕ→ℕ→Mtx
  | 0,_=>⟨1,0,0,1⟩
  | n+1,i=>let m:=mat n (i/2); if i%2=0 then m.goL else m.goR

theorem det (n i : ℕ) : (mat n i).a*(mat n i).d=(mat n i).b*(mat n i).c+1 := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    have v:=ih (i/2)
    rw [mat];split <;> simp only [Mtx.goL,Mtx.goR] <;> nlinarith only [v]

def gain (n i : ℕ) := 4*(mat n i).b*(mat n i).c+1

theorem gain_le (n i p q : ℕ) : gain n i*(p*q)≤((mat n i).act (p,q)).1*((mat n i).act (p,q)).2 := by
  let m:=mat n i
  have eq : m.a*m.d=m.b*m.c+1:=det n i
  have aux : (m.b*m.c*p*q)^2≤(m.a*m.c*p^2)*(m.b*m.d*q^2) := by
    calc
      _ = (m.b*m.c)*(m.b*m.c*p^2*q^2) := by ring
      _ ≤ (m.a*m.d)*(m.b*m.c*p^2*q^2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have z:=two_mul_le_add_of_sq_le_mul (Nat.zero_le (m.a*m.c*p^2)) (Nat.zero_le (m.b*m.d*q^2)) aux
  have rep:=congrArg (fun e=>e*(p*q)) eq
  change (4*m.b*m.c+1)*(p*q)≤(m.a*p+m.b*q)*(m.c*p+m.d*q)
  nlinarith only [z,rep]

def ds (n j : ℕ) := (den n j,den n (j+1))
private theorem pairL (n j : ℕ) : ds (n+1) (2*j)=((ds n j).1,(ds n j).1+(ds n j).2) := by
  simp [ds,den,even_vertex,odd_vertex,add]
private theorem pairR (n j : ℕ) : ds (n+1) (2*j+1)=((ds n j).1+(ds n j).2,(ds n j).2) := by
  simp [ds,den,show 2*j+1+1=2*(j+1) by omega,even_vertex,odd_vertex,add]

theorem at_block (w n j i : ℕ) (lim : i<2^w) :
    ds (n+w) (2^w*j+i)=(mat w i).act (ds n j) := by
  induction w generalizing i with
  | zero=>have z : i=0 := by simpa using lim
          subst i;simp [mat,Mtx.act]
  | succ w ih=>
    have bound : i/2<2^w := by rw [pow_succ] at lim;omega
    have step:=ih (i/2) bound
    have mult : 2^(w+1)*j=2*(2^w*j) := by rw [pow_succ];ring
    rcases Nat.mod_two_eq_zero_or_one i with e|e
    · have id : 2^(w+1)*j+i=2*(2^w*j+i/2) := by rw [mult];omega
      rw [id,Nat.add_succ,pairL,step,mat,if_pos e]
      simp [Mtx.act,Mtx.goL];ring
    · have id : 2^(w+1)*j+i=2*(2^w*j+i/2)+1 := by rw [mult];omega
      rw [id,Nat.add_succ,pairR,step,mat,if_neg (by omega)]
      simp [Mtx.act,Mtx.goR];ring

theorem expand6 (n j i : ℕ) (h : i<64) :
    gain 6 i*(den n j*den n (j+1))≤den (n+6) (64*j+i)*den (n+6) (64*j+i+1) := by
  have small : i<2^6 := h
  have eq:=at_block 6 n j i small
  change _≤(ds (n+6) (2^6*j+i)).1*(ds (n+6) (2^6*j+i)).2
  rw [eq]
  exact gain_le _ _ _ _

theorem uniform_product : 2^400≤((List.range 64).map (gain 6)).prod := by decide +kernel
end MinkowskiLocalSlopes.Mesh.Blocks
