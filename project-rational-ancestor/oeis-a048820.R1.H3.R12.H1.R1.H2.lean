import OMAReductions.R_oeis_a048820_R1_H3_R12_H1_R1

/-! A rational with nondyadic reduced denominator determines a forbidden ancestor at depth e² once its denominator is below 2^e. Credit: @Oceanswave. -/
namespace MinkowskiLocalSlopes.Mesh
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)

theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]


end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
theorem fib_mesh (n j : ℕ) :
    (vertex n j).2≤Nat.fib (n+2) ∧ (vertex n (j+1)).2≤Nat.fib (n+2) ∧
    (vertex n j).2+(vertex n (j+1)).2≤Nat.fib (n+3) := by
  induction n generalizing j with
  | zero=>simp only [vertex];split <;> split <;> decide
  | succ n ih=>
    obtain ⟨a,b,ab⟩:=ih (j/2)
    have fibStep : Nat.fib (n+4)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two (n:=n+2)
    have up : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ (n:=n+2)
    change _≤Nat.fib (n+3) ∧ _≤Nat.fib (n+3) ∧ _≤Nat.fib (n+4)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega

private theorem fib_shift (n : ℕ) : Nat.fib (n+13)≤128*Nat.fib (n+3) ∧ Nat.fib (n+14)≤128*Nat.fib (n+4) := by
  induction n with
  | zero=>decide
  | succ n ih=>
    obtain ⟨a,b⟩:=ih
    exact ⟨b,by change Nat.fib (n+13+2)≤128*Nat.fib (n+3+2);rw [Nat.fib_add_two (n:=n+13),Nat.fib_add_two (n:=n+3)];change Nat.fib (n+13)+Nat.fib (n+14)≤128*(Nat.fib (n+3)+Nat.fib (n+4));omega⟩

private theorem fib_rate (t : ℕ) : Nat.fib (t+2)^10≤2^(7*t+3) := by
  induction t using Nat.strong_induction_on with
  | h t ih=>
    by_cases small : t≤10
    · interval_cases t <;> decide
    let d:=t-10
    have hd : 1≤d := by dsimp [d];omega
    have hdt : t=d+10 := by dsimp [d];omega
    have prev:=ih d (by omega)
    have step:= (fib_shift (d-1)).1
    rw [show d-1+13=t+2 by omega,show d-1+3=d+2 by omega] at step
    calc
      Nat.fib (t+2)^10 ≤ (128*Nat.fib (d+2))^10 := Nat.pow_le_pow_left step _
      _ = 2^70*Nat.fib (d+2)^10 := by rw [mul_pow];rfl
      _ ≤ 2^70*2^(7*d+3) := Nat.mul_le_mul_left _ prev
      _ = 2^(7*t+3) := by rw [←pow_add];congr 1;omega


end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation
open MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq

def root : Box := ⟨0,1,1,1,0,1⟩
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_zero : mesh 0 0=root := rfl
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]

end MinkowskiSeparation
namespace MinkowskiSeparation.Jump
structure Word where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving DecidableEq

def Word.act (w:Word) (s:Box) : Box :=
  ⟨s.a*w.a+s.c*w.b,s.b*w.a+s.d*w.b,s.a*w.c+s.c*w.d,s.b*w.c+s.d*w.d,s.j*w.m+w.j,s.m*w.m⟩
def Word.merge (u w:Word) : Word :=
  ⟨u.a*w.a+u.c*w.b,u.b*w.a+u.d*w.b,u.a*w.c+u.c*w.d,u.b*w.c+u.d*w.d,u.j*w.m+w.j,u.m*w.m⟩
private theorem composition (u w:Word) (s:Box) : (u.merge w).act s=w.act (u.act s) := by
  unfold Word.act Word.merge
  congr 1 <;> ring

def unit : Word := ⟨1,0,0,1,0,1⟩
def lbit : Word := ⟨1,0,1,1,0,2⟩
def rbit : Word := ⟨1,1,0,1,1,2⟩
def short : ℕ→ℕ→Word
  | 0,_=>unit
  | n+1,k=>(short n (k/2)).merge (if k%2=0 then lbit else rbit)


end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
def weight (w:Word) := max (w.a+w.b) (w.c+w.d)
def denMax (s:Box) := max s.b s.d

private theorem act_l (s:Box) : lbit.act s=s.left := by simp [lbit,Word.act,Box.left,Nat.mul_comm]
private theorem act_r (s:Box) : rbit.act s=s.right := by simp [rbit,Word.act,Box.right,Nat.mul_comm]
theorem mesh_word (m I n j:ℕ) (hi:j<2^n) : mesh (m+n) (I*2^n+j)=(short n j).act (mesh m I) := by
  induction n generalizing j with
  | zero=>
    have : j=0:=by simpa using hi
    subst j;simp [short,unit,Word.act,mesh]
  | succ n ih=>
    have prev : j/2<2^n:=by rw [pow_succ] at hi;omega
    rw [short,MinkowskiSeparation.Jump.composition]
    split
    next even=>
      rw [act_l,←ih _ prev]
      have id : I*2^(n+1)+j=2*(I*2^n+j/2):=by rw [pow_succ,←Nat.mul_assoc];omega
      rw [id]
      exact mesh_left _ _
    next odd=>
      rw [act_r,←ih _ prev]
      have id : I*2^(n+1)+j=2*(I*2^n+j/2)+1:=by rw [pow_succ,←Nat.mul_assoc];omega
      rw [id]
      exact mesh_right _ _

def Positive (w:Word) := 0<w.a ∧ 0<w.b ∧ 0<w.c ∧ 0<w.d
open MinkowskiLocalSlopes.Mesh
def VertexLaws (V:ℕ→ℕ→ℕ×ℕ) := ((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧
      (∀ n i,V (n+1) (2*i)=V n i) ∧
      (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2)))

private theorem only_vertex {V:ℕ→ℕ→ℕ×ℕ} (h:VertexLaws V) (n i:ℕ) : V n i=vertex n i := by
  obtain ⟨zero,even,odd⟩:=h
  induction n generalizing i with
  | zero=>exact zero i
  | succ n ih=>
    by_cases bit : i%2=0
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j:=⟨i/2,by omega⟩
      rw [even,even_vertex,ih]
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j+1:=⟨i/2,by omega⟩
      rw [odd,odd_vertex,ih,ih];rfl


end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh

def Track (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ s.c ∧ (s.j:ℝ) ≤ s.m*x ∧ (s.m:ℝ)*x ≤ s.j+1
def Touch (s:Box) := 27549*s.m ≤ 65536*(s.j+1) ∧ 65536*s.j ≤ 27550*s.m
def Live (s:Box) := Touch s ∧ s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m
instance (s:Box) : Decidable (Live s):=by unfold Live Touch;infer_instance

private theorem up_left {s:Box} {x:ℝ} (h:Track s.left x ∧ Touch s.left) : Track s x ∧ Touch s := by
  obtain ⟨⟨a,c,l,r⟩,⟨t,u⟩⟩:=h
  simp only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a c l r t u
  refine ⟨⟨a,?_,?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith only [a,c]
  · nlinarith only [l]
  · nlinarith only [r]
  · omega
  · omega

private theorem up_right {s:Box} {x:ℝ} (h:Track s.right x ∧ Touch s.right) : Track s x ∧ Touch s := by
  obtain ⟨⟨a,c,l,r⟩,⟨t,u⟩⟩:=h
  simp only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a c l r t u
  refine ⟨⟨?_,c,?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith only [a,c]
  · nlinarith only [l]
  · nlinarith only [r]
  · omega
  · omega

theorem track_ancestor {k i t:ℕ} {x:ℝ} (h:Track (mesh (k+t) i) x ∧ Touch (mesh (k+t) i)) :
    Track (mesh k (i/2^t)) x ∧ Touch (mesh k (i/2^t)) := by
  induction t generalizing i with
  | zero=>simpa using h
  | succ t ih=>
    have prior : Track (mesh (k+t) (i/2)) x ∧ Touch (mesh (k+t) (i/2)):=by
      by_cases even : i%2=0
      · have e : i=2*(i/2):=by omega
        have a:mesh (k+(t+1)) i=(mesh (k+t) (i/2)).left:=by nth_rw 1 [e];exact mesh_left .. 
        exact up_left (a ▸ h)
      · have e : i=2*(i/2)+1:=by omega
        have a:mesh (k+(t+1)) i=(mesh (k+t) (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
        exact up_right (a ▸ h)
    simpa only [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm 2 (2^t)] using ih prior

theorem live_of_track {s:Box} {x:ℝ} (h:Track s x ∧ Touch s) : Live s := by
  obtain ⟨⟨a,c,l,r⟩,win⟩:=h
  refine ⟨win,?_,?_⟩
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) s.m),
        mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) s.b)] : (s.a:ℝ)*s.m ≤ ((s.j:ℝ)+1)*s.b)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) s.m),
        mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) s.d)] : (s.j:ℝ)*s.d ≤ (s.c:ℝ)*s.m)

theorem track_of_live {n i:ℕ} (hi:i<2^n) (h:Live (mesh n i)) : ∃ x:ℝ,Track (mesh n i) x ∧ Touch (mesh n i) := by
  let s:=mesh n i
  obtain ⟨win,l,r⟩:=h
  have b : 0<(s.b:ℝ):=by exact_mod_cast positive n i
  have d : 0<(s.d:ℝ):=by exact_mod_cast positive n (i+1)
  have m : 0<(s.m:ℝ):=by exact_mod_cast (show 0<2^n by positivity)
  have det : (s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast oriented n i hi
  have L : (s.a:ℝ)*s.m ≤ ((s.j:ℝ)+1)*s.b:=by exact_mod_cast l
  have R : (s.j:ℝ)*s.d ≤ (s.c:ℝ)*s.m:=by exact_mod_cast r
  let x:=max ((s.a:ℝ)/s.b) ((s.j:ℝ)/s.m)
  have x1 : x ≤ (s.c:ℝ)/s.d:=max_le ((div_le_div_iff₀ b d).mpr (by nlinarith only [det])) ((div_le_div_iff₀ m d).mpr R)
  have x2 : x ≤ ((s.j:ℝ)+1)/s.m:=max_le ((div_le_div_iff₀ b m).mpr L) (by gcongr <;> linarith)
  refine ⟨x,⟨(div_le_iff₀ b).mp (le_max_left ..),(le_div_iff₀ d).mp x1,?_,?_⟩,win⟩
  · simpa only [mul_comm x] using (div_le_iff₀ m).mp (show (s.j:ℝ)/s.m ≤ x from le_max_right ..)
  · simpa only [mul_comm x] using (le_div_iff₀ m).mp x2

def UniqueAt (n j:ℕ) := ∀ i:ℕ,i<2^n → Live (mesh n i) → i=j

end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh
/-- A rational in the dyadic cell must also belong to the Farey cell if its denominator
times each endpoint denominator is smaller than the dyadic scale. -/
theorem enters {a b c d i M p q:ℕ}
    (left:a*M≤(i+1)*b) (right:i*d≤M*c)
    (ql:i*q≤M*p) (qr:M*p≤(i+1)*q) (smL:b*q<M) (smR:d*q<M) :
    a*q≤b*p ∧ p*d≤c*q:=by
  constructor
  · by_contra! bad
    have gap : b*p+1≤a*q:=bad
    nlinarith only [Nat.mul_le_mul_right q left,Nat.mul_le_mul_right b ql,Nat.mul_le_mul_right M gap,smL]
  · by_contra! bad
    have gap : c*q+1≤p*d:=bad
    nlinarith only [Nat.mul_le_mul_right q right,Nat.mul_le_mul_right d qr,Nat.mul_le_mul_right M gap,smR]

theorem closed_den {a b c d p q:ℕ} (det:b*c=a*d+1) (qp:0<q)
    (lo:a*q≤b*p) (hi:p*d≤c*q) : min b d≤q:=by
  let u:=b*p-a*q
  let v:=c*q-p*d
  have eu : a*q+u=b*p:=by dsimp [u];omega
  have ev : p*d+v=c*q:=by dsimp [v];omega
  have sum : b*v+d*u=q:=by
    nlinarith only [congrArg (·*q) det,congrArg (d*·) eu,congrArg (b*·) ev]
  by_cases vz:v=0
  · rw [vz,Nat.mul_zero,Nat.zero_add] at sum
    have up : 1≤u:=by
      by_contra! h
      have zz : u=0:=by omega
      rw [zz,Nat.mul_zero] at sum
      omega
    exact (min_le_right ..).trans (sum ▸ (by simpa using Nat.mul_le_mul_left d up))
  · have vp : 1≤v:=by omega
    have bnd:=Nat.mul_le_mul_left b vp
    simp only [Nat.mul_one] at bnd
    exact (min_le_left ..).trans (by omega)

theorem fib_small {q e n:ℕ} (height:q<2^e) (late:10*e+3≤3*n) :
    q*Nat.fib (n+2)<2^n:=by
  have fp:0<Nat.fib (n+2):=Nat.fib_pos.mpr (by omega)
  have first:=Nat.mul_lt_mul_of_pos_right height fp
  have bound : (2^e*Nat.fib (n+2))^10 ≤ (2^n)^10:=by
    rw [mul_pow,←pow_mul,←pow_mul]
    calc
      _ ≤ (2:ℕ)^(e*10)*2^(7*n+3):=Nat.mul_le_mul_left _ (MinkowskiLocalSlopes.Mesh.Orbit.fib_rate n)
      _ = 2^(e*10+(7*n+3)):= (pow_add ..).symm
      _ ≤ 2^(n*10):=Nat.pow_le_pow_right (by decide) (by omega)
  have base : 2^e*Nat.fib (n+2)≤2^n:=by
    by_contra! bad
    exact (not_lt_of_ge bound) (Nat.pow_lt_pow_left bad (by decide))
  exact first.trans_le base

theorem rational_shadow {n i p q:ℕ} (hi:i<2^n) (qp:0<q)
    (left:(mesh n i).a*2^n≤(i+1)*(mesh n i).b) (right:i*(mesh n i).d≤2^n*(mesh n i).c)
    (ql:i*q≤2^n*p) (qr:2^n*p≤(i+1)*q) (small:q*Nat.fib (n+2)<2^n) :
    min (mesh n i).b (mesh n i).d≤q:=by
  obtain ⟨b,d,_⟩:=Orbit.fib_mesh n i
  have lows : (mesh n i).b*q<2^n:=(Nat.mul_le_mul_right _ b).trans_lt (by simpa [Nat.mul_comm] using small)
  have upps : (mesh n i).d*q<2^n:=(Nat.mul_le_mul_right _ d).trans_lt (by simpa [Nat.mul_comm] using small)
  obtain ⟨h,k⟩:=enters left right ql qr lows upps
  exact closed_den (oriented n i hi) qp h k
end MinkowskiSeparation.Shadow
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
private theorem positive_sum {w:Word} (h:Positive w) (s:Box) :
    s.b+s.d ≤ (w.act s).b ∧ s.b+s.d ≤ (w.act s).d:=by
  obtain ⟨a,b,c,d⟩:=h
  have A:=Nat.mul_le_mul_left s.b a
  have B:=Nat.mul_le_mul_left s.d b
  have C:=Nat.mul_le_mul_left s.b c
  have D:=Nat.mul_le_mul_left s.d d
  change s.b+s.d ≤ s.b*w.a+s.d*w.b ∧ s.b+s.d ≤ s.b*w.c+s.d*w.d
  simp only [Nat.mul_one] at A B C D
  omega

theorem short_entries {m w:ℕ} (word : w < 2^m) :
    0 < (short m w).a ∧ 0 < (short m w).d ∧
    (0 < w → 0 < (short m w).b) ∧ (w+1 < 2^m → 0 < (short m w).c):=by
  induction m generalizing w with
  | zero=>
    have z:w=0:=by simpa using word
    subst w;simp [short,unit]
  | succ m ih=>
    rw [pow_succ] at word ⊢
    obtain ⟨a,d,b,c⟩:=ih (w:=w/2) (by omega)
    rw [short]
    split
    next even=>
      simp only [Word.merge,lbit,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
      omega
    next odd=>
      simp only [Word.merge,rbit,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
      omega

theorem mixed_words {m w:ℕ} (nonzero:0 < w) (nonfull:w+1 < 2^m) : Positive (short m w):=by
  obtain ⟨a,d,b,c⟩:=short_entries (show w < 2^m by omega)
  exact ⟨a,b nonzero,c nonfull,d⟩


end MinkowskiSeparation.Shadow
namespace MinkowskiSeparation.Shadow
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth
def idx (p q n:ℕ):ℕ:=2^n*p/q
/-- The next e binary digits of p/q include both bits once 2^e>q, whenever the remainder is nonzero. -/
theorem block_digits {p q n e:ℕ} (qp:0 < q) (large:q < 2^e) (nz:¬q∣2^n*p) :
    ∃ w:ℕ,0 < w ∧ w+1 < 2^e ∧ idx p q (n+e)=idx p q n*2^e+w:=by
  let r:=2^n*p%q
  have rp : 0 < r:=by
    by_contra! none
    apply nz
    exact Nat.dvd_of_mod_eq_zero (by change r=0;omega)
  have rq : r < q:=Nat.mod_lt _ qp
  let M:ℕ:=2^e
  let w:=M*r/q
  have wp : 1 ≤ w:=by
    apply (Nat.le_div_iff_mul_le qp).mpr
    have h:=Nat.mul_le_mul_left M (show 1≤r by omega)
    dsimp [M] at *;simp only [Nat.mul_one,Nat.one_mul] at *;omega
  have rem : w*q ≤ M*r:=Nat.div_mul_le_self _ _
  have sp : w+1 < M:=by
    by_contra! many
    have h:=Nat.mul_le_mul_right q many
    have high:=Nat.mul_le_mul_left M (show r+1≤q by omega)
    nlinarith only [h,rem,high,show q<M from large]
  refine ⟨w,wp,sp,?_⟩
  have divmod : r+q*idx p q n=2^n*p:=Nat.mod_add_div _ _
  have parts : 2^(n+e)*p=M*r+(idx p q n*M)*q:=by
    rw [pow_add];dsimp [M];nlinarith only [congrArg (·*(2^e)) divmod]
  unfold idx at ⊢
  rw [parts,Nat.add_mul_div_right _ _ qp]
  exact Nat.add_comm .. 

theorem all_den_grow {p q e:ℕ} (qp:0 < q) (large:q < 2^e) (nondyadic:∀ n:ℕ,¬q∣2^n*p)
    (t:ℕ) : 2^t ≤ min (mesh (t*e) (idx p q (t*e))).b (mesh (t*e) (idx p q (t*e))).d:=by
  induction t with
  | zero=>
    simp only [Nat.zero_mul,pow_zero,le_min_iff]
    exact ⟨positive 0 _,positive 0 _⟩
  | succ t ih=>
    obtain ⟨w,wp,ws,ix⟩:=block_digits (n:=t*e) qp large (nondyadic _)
    rw [Nat.succ_mul,ix,mesh_word _ _ _ _ (by omega),pow_succ]
    obtain ⟨b,d⟩:=le_min_iff.mp ih
    obtain ⟨x,y⟩:=MinkowskiSeparation.Shadow.positive_sum (mixed_words wp ws) (mesh (t*e) (idx p q (t*e)))
    apply le_min <;> omega

theorem nondyadic_diagonal {p q e:ℕ} (qp:0 < q) (fit:p < q) (large:q < 2^e)
    (four:4 ≤ e) (nondyadic:∀ n:ℕ,¬q∣2^n*p) :
    let s:=mesh (e*e) (idx p q (e*e))
    ¬(s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m):=by
  dsimp only
  rintro ⟨left,right⟩
  let n:=e*e
  have lt:idx p q n < 2^n:=by
    apply (Nat.div_lt_iff_lt_mul qp).mpr
    exact Nat.mul_lt_mul_of_pos_left fit (by positivity)
  have lo : idx p q n*q ≤ 2^n*p:=Nat.div_mul_le_self _ _
  have up : 2^n*p ≤ (idx p q n+1)*q:=by simpa only [idx,Nat.mul_comm q] using (Nat.lt_mul_div_succ (2^n*p) qp).le
  have late:10*e+3 ≤ 3*n:=by
    have h:=Nat.mul_le_mul_left e four
    dsimp [n];nlinarith only [h,four]
  have cap:=rational_shadow lt qp left (by simpa [mesh,Nat.mul_comm] using right) lo up (fib_small large late)
  have low:=all_den_grow qp large nondyadic e
  exact (not_lt_of_ge (low.trans cap)) large
theorem nondyadic_exclusion {p q e:ℕ} (qp:0 < q) (fit:p < q) (large:q < 2^e)
    (four:4 ≤ e) (nondyadic:∀ n:ℕ,¬q∣2^n*p) :
    ¬ Live (mesh (e*e) (idx p q (e*e))):=fun h=>nondyadic_diagonal qp fit large four nondyadic h.2
end MinkowskiSeparation.Shadow
namespace MinkowskiSeparation.Shadow
open MinkowskiSeparation.CenterGrowth MinkowskiLocalSlopes.Mesh
theorem rational_ancestors : OMA.R_oeis_a048820_R1_H3_R12_H1_R1.H2:=by
  intro V laws n i hi meets removed
  have same:V=vertex:=funext fun n=>funext fun i=>MinkowskiSeparation.CenterGrowth.only_vertex laws n i
  subst V
  obtain ⟨wl,wr,dlo,dup⟩:=meets
  have live:Live (mesh n i):=⟨⟨wl,wr⟩,dlo,dup⟩
  obtain ⟨e,p,q,four,qp,pq,large,nd,small,ix⟩:=removed
  let k:=e*e
  have add:k+(n-k)=n:=by dsimp [k];omega
  obtain ⟨x,hx⟩:=track_of_live hi live
  have hx':Track (mesh (k+(n-k)) i) x ∧ Touch (mesh (k+(n-k)) i):=by rw [add];exact hx
  have parent:=live_of_track (track_ancestor (k:=k) (t:=n-k) hx')
  change Live (mesh (e*e) (i/2^(n-e*e))) at parent
  rw [ix] at parent
  exact nondyadic_exclusion qp pq large four nd parent
end MinkowskiSeparation.Shadow

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R12_H1_R1.H2 := MinkowskiSeparation.Shadow.rational_ancestors
