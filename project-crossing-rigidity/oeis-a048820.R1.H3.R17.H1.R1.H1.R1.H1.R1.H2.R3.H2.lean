import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R3
/-! Recurrence and integer tests for downward crossings of the diagonal. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks

-- RunGrowthPotential
namespace MinkowskiSeparation.RunGrowth
def potential (Q P:ℕ) := min (26562500000*Q+21562500000*P)
  (min (26682265050*Q+20329344800*P)
  (min (28867669616*Q+9021146755*P) (30618750000*Q+7100000000*P)))
theorem one_run {r Q P:ℕ} (pos:0<r) (short:r ≤ 4) (ord:P ≤ Q) :
    71^r*potential Q P ≤ 50^r*potential (r*Q+P) Q:=by
  interval_cases r <;> simp only [potential] <;> norm_num <;> omega
theorem monotone {Q P A B:ℕ} (h:Q ≤ A) (g:P ≤ B) : potential Q P ≤ potential A B:=by
  unfold potential
  gcongr
def den : List ℕ→ℕ×ℕ
  | []=>(1,1)
  | r::rs=>let prev:=den rs; (r*prev.1+prev.2,prev.1)
def good : List ℕ→ℕ
  | []=>0
  | r::rs=> (if r ≤ 4 then r else 0)+good rs
def long : List ℕ→ℕ
  | []=>0
  | r::rs=> (if r ≤ 4 then 0 else r)+long rs
theorem split_digits (rs:List ℕ): good rs+long rs=rs.sum:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp only [good,long,List.sum_cons];split <;> omega
theorem order (rs:List ℕ) (positive:∀ r∈rs,0<r) : (den rs).2 ≤ (den rs).1:=by
  cases rs with
  | nil=>rfl
  | cons r rs=>
    have rpos:1 ≤ r:=positive r (by simp)
    have z:=Nat.mul_le_mul_right (den rs).1 rpos
    simp only [den,Nat.one_mul] at *;omega
theorem growth (rs:List ℕ) (positive:∀ r∈rs,0<r) :
    71^(good rs)*potential 1 1 ≤ 50^(good rs)*potential (den rs).1 (den rs).2:=by
  induction rs with
  | nil=>simp [good,den]
  | cons r rs ih=>
    have tail:∀ t∈rs,0<t:=fun t ht=>positive t (by simp [ht])
    have pos:=positive r (by simp)
    have ord:=order rs tail
    have past:=ih tail
    by_cases small:r ≤ 4
    · simp only [good,if_pos small,pow_add,den]
      calc
        _ = 71^r*(71^(good rs)*potential 1 1):=by ring
        _ ≤ 71^r*(50^(good rs)*potential (den rs).1 (den rs).2):=Nat.mul_le_mul_left _ past
        _ = 50^(good rs)*(71^r*potential (den rs).1 (den rs).2):=by ring
        _ ≤ 50^(good rs)*(50^r*potential (r*(den rs).1+(den rs).2) (den rs).1):=
          Nat.mul_le_mul_left _ (one_run pos small ord)
        _ = _:=by ring
    · simp only [good,if_neg small,Nat.zero_add,den]
      apply past.trans (Nat.mul_le_mul_left _ (monotone _ ord))
      have z:=Nat.mul_le_mul_right (den rs).1 (show 1 ≤ r by omega)
      simp only [Nat.one_mul] at z;omega
theorem growth_bound (rs:List ℕ) (positive:∀ r∈rs,0<r) :
    (71/50:ℝ)^(good rs) ≤ 2*(den rs).1:=by
  have pot:=growth rs positive
  have ord:=order rs positive
  have cap:potential (den rs).1 (den rs).2 ≤ 2*potential 1 1*(den rs).1:=by
    unfold potential
    norm_num
    omega
  have a:=pot.trans (Nat.mul_le_mul_left _ cap)
  have qr:(0:ℝ)<potential 1 1:=by norm_num [potential]
  rw [div_pow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a:=(potential 1 1:ℝ)) _ qr
  push_cast at *
  exact_mod_cast (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using a :
    71^good rs*potential 1 1 ≤ 2*(den rs).1*50^good rs*potential 1 1)
end MinkowskiSeparation.RunGrowth

-- DyadicMesh
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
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
noncomputable def point (n j : ℕ) : ℝ := (vertex n j).1/(vertex n j).2
theorem width (n j : ℕ) (lt : j<2^n) :
    point n (j+1)-point n j=1/((vertex n j).2*(vertex n (j+1)).2:ℝ) := by
  have h : ((vertex n j).2:ℝ)*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by exact_mod_cast oriented n j lt
  have a : ((vertex n j).2:ℝ)≠0 := by exact_mod_cast (positive n j).ne'
  have b : ((vertex n (j+1)).2:ℝ)≠0 := by exact_mod_cast (positive n (j+1)).ne'
  unfold point
  field_simp [a,b]
  linarith
end MinkowskiLocalSlopes.Mesh

-- DyadicFiber
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
  induction n generalizing j with
  | zero=>have hj : j≤4 := lim
          interval_cases j <;> decide
  | succ n ih=>
    have lim' : j≤2^(n+2)*2 := by simpa only [show n+1+2=n+2+1 by omega,pow_succ (n:=n+2)] using lim
    have a:=ih (j/2) (by omega)
    change (vertex (n+2+1) j).2<2^(n+2+1)
    rw [vertex,pow_succ]
    split
    · omega
    · rename_i h
      have b:=ih (j/2+1) (by omega)
      dsimp [add];omega
end MinkowskiLocalSlopes.Mesh.Orbit

-- SeparationMesh
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
end MinkowskiSeparation

-- RunWordMesh
namespace MinkowskiSeparation.RunGrowth
open MinkowskiLocalSlopes.Mesh
/-- The list gives the run lengths starting at the low-order end of the word. -/
def index : Bool → List ℕ → ℕ
  | _,[]=>0
  | bit,r::rs=>index (!bit) rs*2^r+(if bit then 2^r-1 else 0)
theorem zeros (n i r:ℕ) :
    (mesh (n+r) (i*2^r)).b=(mesh n i).b ∧
    (mesh (n+r) (i*2^r)).d=r*(mesh n i).b+(mesh n i).d:=by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [show i*2^(r+1)=2*(i*2^r) by rw [pow_succ];ring,show n+(r+1)=n+r+1 by omega,mesh_left]
    simp only [Box.left,ih.1,ih.2,Nat.add_mul,Nat.one_mul]
    constructor <;> first | trivial | ring | omega
theorem ones (n i r:ℕ) :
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
end MinkowskiSeparation.RunGrowth

-- EveryRunWord
namespace MinkowskiSeparation.RunGrowth
theorem stretch (bit:Bool) (r:ℕ) (rs:List ℕ) :
    index bit ((r+1)::rs)=2*index bit (r::rs)+(if bit then 1 else 0):=by
  cases bit
  · simp only [index,Bool.not_false,Bool.false_eq_true,if_false,Nat.add_zero,pow_succ];ring
  · simp only [index,Bool.not_true,Bool.true_eq,if_true,pow_succ,←Nat.mul_assoc]
    have pos:0<(2:ℕ)^r:=by positivity
    omega
theorem represent (n i:ℕ) (size:i < 2^n) :
    ∃ bit:Bool,∃ rs:List ℕ,(∀ r∈rs,0<r) ∧ rs.sum=n ∧ index bit rs=i:=by
  induction n generalizing i with
  | zero=>
    have z:i=0:=by simpa using size
    exact ⟨false,[],by simp,by simp,z ▸ rfl⟩
  | succ n ih=>
    have small:i/2 < 2^n:=by rw [pow_succ] at size;omega
    obtain ⟨last,rs,pos,len,code⟩:=ih (i/2) small
    obtain ⟨bit,expr⟩ : ∃ bit:Bool,2*(i/2)+(if bit then 1 else 0)=i:=by
      rcases Nat.mod_two_eq_zero_or_one i with even|odd
      · exact ⟨false,by simp;omega⟩
      · exact ⟨true,by simp;omega⟩
    by_cases same:last=bit
    · subst last
      cases rs with
      | nil=>
        refine ⟨bit,[1],by simp,by simpa using congrArg Nat.succ len,?_⟩
        have z:i/2=0:=code.symm
        cases bit <;> simpa [index,z] using expr
      | cons r rs=>
        refine ⟨bit,(r+1)::rs,?_,?_,?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with h|h
          · omega
          · exact pos _ (List.mem_cons_of_mem _ h)
        · simp only [List.sum_cons] at len ⊢;omega
        · rw [stretch,code,expr]
    · have flip:(!bit)=last:=by revert same;cases bit <;> cases last <;> decide
      refine ⟨bit,1::rs,?_,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with h|h
        · omega
        · exact pos _ h
      · simp [len,Nat.add_comm]
      · simpa [index,flip,code,Nat.mul_comm] using expr
end MinkowskiSeparation.RunGrowth

-- SmallDenRunFrequency
namespace MinkowskiSeparation.RunGrowth
theorem min_growth (rs:List ℕ) (pos:∀ r∈rs,0<r) :
    (71/50:ℝ)^(good rs) ≤ 9*(den rs).2:=by
  cases rs with
  | nil=>norm_num [den,good]
  | cons r rs=>
    have tail:=growth_bound rs (fun t ht=>pos t (by simp [ht]))
    have count:(if r ≤ 4 then r else 0) ≤ 4:=by split <;> omega
    have a:(71/50:ℝ)^(if r ≤ 4 then r else 0) ≤ (71/50:ℝ)^4:=
      pow_le_pow_right₀ (by norm_num) count
    rw [good,pow_add]
    change _ ≤ 9*((den rs).1:ℝ)
    calc
      _ ≤ (71/50:ℝ)^4*(2*(den rs).1):=mul_le_mul a tail (by positivity) (by positivity)
      _ ≤ _:=by norm_num;nlinarith only [Nat.cast_nonneg (α:=ℝ) (den rs).1]
noncomputable def rate : ℝ := (71/50:ℝ)^198/2^100
theorem density_budget {K:ℕ} {rs:List ℕ} (pos:∀ r∈rs,0<r)
    (slow:(den rs).2^2 ≤ K*2^rs.sum) (few:100*long rs ≤ rs.sum) :
    rate^rs.sum ≤ (81*(K:ℝ))^100:=by
  let a:ℝ:=71/50
  let A:ℝ:=a^198/2^100
  have ag:1 ≤ a:=by norm_num [a]
  let n:=rs.sum
  let g:=good rs
  have sum:=split_digits rs
  have count:198*n ≤ 200*g:=by dsimp [n,g];omega
  have grow:a^g ≤ 9*(den rs).2:=min_growth rs pos
  have sqR:((den rs).2:ℝ)^2 ≤ (K:ℝ)*2^n:=by exact_mod_cast slow
  have sq:a^(g*2) ≤ (81*(K:ℝ))*2^n:=by
    rw [pow_mul]
    have v:=pow_le_pow_left₀ (show 0 ≤ a^g by positivity) grow 2
    nlinarith only [v,sqR]
  have all:=pow_le_pow_left₀ (show 0 ≤ a^(g*2) by positivity) sq 100
  rw [←pow_mul,mul_pow,←pow_mul,show g*2*100=200*g by omega] at all
  have lower:a^(198*n) ≤ a^(200*g):=pow_le_pow_right₀ ag count
  have stop:A^n ≤ (81*(K:ℝ))^100:=by
    dsimp only [A];rw [div_pow,←pow_mul,←pow_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [Nat.mul_comm 100 n] using lower.trans all
  exact stop
theorem explicit_threshold {rs:List ℕ} (pos:∀ r∈rs,0<r) (early:6300 ≤ rs.sum)
    (slow:(den rs).2^2 ≤ 4*2^rs.sum) : rs.sum < 100*long rs:=by
  have gt:(28/25:ℝ) ≤ rate:=by norm_num [rate]
  have d:(2:ℝ) ≤ rate^7:=(by norm_num : (2:ℝ) ≤ (28/25)^7).trans (pow_le_pow_left₀ (by norm_num) gt 7)
  have lp:(1:ℝ) ≤ rate:=(by norm_num : (1:ℝ) ≤ 28/25).trans gt
  have lim:(81*(4:ℝ))^100 < rate^rs.sum:=calc
    _ < (2^9:ℝ)^100:=pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
    _ = (2:ℝ)^900:=by rw [←pow_mul]
    _ ≤ (rate^7)^900:=pow_le_pow_left₀ (by norm_num) d 900
    _ = rate^6300:=by rw [←pow_mul]
    _ ≤ rate^rs.sum:=pow_le_pow_right₀ lp early
  by_contra! few
  exact (not_lt_of_ge (density_budget pos slow few)) lim
theorem minimum (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r) :
    min (mesh rs.sum (index bit rs)).b (mesh rs.sum (index bit rs)).d=(den rs).2:=by
  obtain ⟨a,b⟩:=endpoints rs bit
  rw [a,b]
  cases bit <;> simpa using (order rs pos)
end MinkowskiSeparation.RunGrowth

-- CenterGrowth
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2
end MinkowskiLocalSlopes.Mesh

-- BlockGain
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
def ds (n j : ℕ) := (den n j,den n (j+1))
theorem pairL (n j : ℕ) : ds (n+1) (2*j)=((ds n j).1,(ds n j).1+(ds n j).2) := by
  simp [ds,den,even_vertex,odd_vertex,add]
theorem pairR (n j : ℕ) : ds (n+1) (2*j+1)=((ds n j).1+(ds n j).2,(ds n j).2) := by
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
end MinkowskiLocalSlopes.Mesh.Blocks

-- TangentContactBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
open scoped Topology
theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]
end MinkowskiSeparation.MixedGrowth.Chords

-- AdjacentReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
theorem deficit_area {M i a b c d:ℕ} (det:b*c=a*d+1)
    (left:M*a < i*b) (right:(i+1)*d < M*c):
    b*d+b+d ≤ M:=by
  have du:d*(M*a+1) ≤ d*(i*b):=Nat.mul_le_mul_left _ left
  have bv:b*((i+1)*d+1) ≤ b*(M*c):=Nat.mul_le_mul_left _ right
  have equal:=congrArg (fun k:ℕ=>M*k) det
  nlinarith only [du,bv,equal]
theorem reversed_edge_area {n i:ℕ} (rev:reversedEdge n i):
    let b:=(vertex n i).2
    let d:=(vertex n (i+1)).2
    b*d+b+d ≤ 2^n:=
  deficit_area (oriented n i rev.1) rev.2.2.2.1 rev.2.2.2.2
end MinkowskiSeparation.MixedGrowth.Chords

-- ArithmeticReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
theorem nonzero_vertex {n i:ℕ} (fit:i≤2^n) (lo:0 < (vertex n i).1)
    (hi:2*(vertex n i).1 < (vertex n i).2):i*(vertex n i).2≠2^n*(vertex n i).1:=by
  induction n generalizing i with
  | zero=>
    norm_num at fit
    interval_cases i <;> norm_num [vertex] at *
  | succ n ih=>
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · obtain ⟨j,rfl⟩:∃j,i=2*j:=⟨i/2,by omega⟩
      rw [even_vertex] at lo hi ⊢
      rw [pow_succ] at fit ⊢
      intro eq
      apply ih (by omega : j≤2^n) lo hi
      nlinarith only [eq]
    · cases n with
      | zero=>
        norm_num at fit
        interval_cases i <;> norm_num [vertex,add] at *
      | succ n=>
        intro eq
        have cop:Nat.Coprime (2^(n+2)) i:=(Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left _
        have dvd:2^(n+2) ∣ i*(vertex (n+2) i).2:=eq ▸ dvd_mul_right _ _
        exact (not_le_of_gt (MinkowskiLocalSlopes.Mesh.Orbit.small_denom n i fit)) (Nat.le_of_dvd (positive (n+2) i) (cop.dvd_of_dvd_mul_left dvd))
theorem bounds_at (n k:ℕ):
    (5*(vertex n k).2 < 12*(vertex n k).1 ↔ 5/12 < point n k) ∧
    (7*(vertex n k).1 < 3*(vertex n k).2 ↔ point n k < 3/7):=by
  have dp:0 < ((vertex n k).2:ℝ):=by exact_mod_cast positive n k
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) dp,div_lt_div_iff₀ dp (by norm_num : (0:ℝ) < 7)]
  norm_cast
  constructor <;> simp only [Nat.mul_comm]
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversalDescent
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
theorem edge_children {n i:ℕ} (rev:reversedEdge n i):
  (reversedEdge (n+1) (2*i) ∨ reversedEdge (n+1) (2*i+1)) ∧
  ¬(reversedEdge (n+1) (2*i) ∧ reversedEdge (n+1) (2*i+1)):=by
  obtain ⟨fit,lo,hi,up,dn⟩:=rev
  let m:=2*i+1
  have ml:2*i ≤ m:=by dsimp [m];omega
  have mr:m≤2*(i+1):=by dsimp [m];omega
  have bound:2*(i+1)≤2^(n+1):=by rw [pow_succ];omega
  have e (j:ℕ):point (n+1) (2*j)=point n j:=by unfold point;rw [even_vertex]
  have l:5/12 < point (n+1) m:=by
    apply lt_of_lt_of_le _ (point_order ml (mr.trans bound))
    rw [e];exact (bounds_at ..).1.mp lo
  have r:point (n+1) m < 3/7:=by
    apply lt_of_le_of_lt (point_order mr bound) _
    rw [e];exact (bounds_at ..).2.mp hi
  have l':5*(vertex (n+1) m).2 < 12*(vertex (n+1) m).1:=(bounds_at ..).1.mpr l
  have r':7*(vertex (n+1) m).1 < 3*(vertex (n+1) m).2:=(bounds_at ..).2.mpr r
  have neq:=nonzero_vertex (mr.trans bound) (by omega) (by omega)
  have pos:2^(n+1)*(vertex (n+1) (2*i)).1 < 2*i*(vertex (n+1) (2*i)).2:=by
    rw [even_vertex,pow_succ];nlinarith only [up]
  have neg:2*(i+1)*(vertex (n+1) (2*(i+1))).2 < 2^(n+1)*(vertex (n+1) (2*(i+1))).1:=by
    rw [even_vertex,pow_succ];nlinarith only [dn]
  have eq:2*i+1+1=2*(i+1):=by omega
  constructor
  · rcases lt_or_gt_of_ne neq with low|high
    · apply Or.inl
      exact ⟨by omega,by rw [even_vertex];exact lo,r',pos,low⟩
    · apply Or.inr
      refine ⟨by omega, l',?_,high,?_⟩
      · rw [eq,even_vertex];exact hi
      · rw [eq];exact neg
  · rintro ⟨left,right⟩
    exact (not_lt_of_ge left.2.2.2.2.le) right.2.2.2.1
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversalCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset
instance (n i : ℕ) : Decidable (reversedEdge n i) := by unfold reversedEdge;infer_instance
def reversedChild (n i : ℕ) := if reversedEdge (n+1) (2*i) then 2*i else 2*i+1
theorem child_on_edge {n i : ℕ} (hi:reversedEdge n i) :
    reversedEdge (n+1) (reversedChild n i) := by
  unfold reversedChild
  split <;> rename_i h
  · exact h
  · exact (edge_children hi).1.resolve_left h
@[simp] theorem child_parent (n i : ℕ) : reversedChild n i/2=i := by
  unfold reversedChild
  split <;> omega
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversedRunAncestors
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth
def descent (n i:ℕ):ℕ→ℕ
  | 0=>i
  | k+1=>reversedChild (n+k) (descent n i k)
theorem descent_reversed {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) :
    reversedEdge (n+k) (descent n i k) := by
  induction k with
  | zero=>exact rev
  | succ k ih=>exact child_on_edge ih
theorem descent_parent (n i k t:ℕ):
    descent n i (k+t)/2^t=descent n i k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [show k+(t+1)=(k+t)+1 by omega,descent,pow_succ',←Nat.div_div_eq_div_mul,child_parent,ih]
theorem run_parent (bit:Bool) (r:ℕ) (rs:List ℕ) : index bit (r::rs)/2^r=index (!bit) rs := by
  have p:0<2^r:=(Nat.two_pow_pos r)
  have i (j h:ℕ) (lt:h<2^r) : (j*2^r+h)/2^r=j:=by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt lt,Nat.zero_add]
  cases bit <;> apply i <;> simp
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversedRationalInterior
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks
theorem mediant_floor {a b c d p q:ℕ} (det:b*c=a*d+1) (left:a*q<b*p) (right:p*d<c*q):b+d≤q:=by
  have L:=Nat.mul_le_mul_left d (show a*q+1≤b*p from left)
  have R:=Nat.mul_le_mul_left b (show p*d+1≤c*q from right)
  nlinarith only [L,R,congrArg (·*q) det]
theorem dyadic_inside_reversal {n i p q:ℕ} (rev:reversedEdge n i) (qp:0<q)
    (left:i*q≤2^n*p) (right:2^n*p≤(i+1)*q):
    (mesh n i).b+(mesh n i).d≤q:=by
  let v:=mesh n i
  let M:=2^n
  have mp:0<M:=Nat.two_pow_pos n
  have A:M*v.a < i*v.b:=rev.2.2.2.1
  have B:(i+1)*v.d < M*v.c:=rev.2.2.2.2
  change i*q≤M*p at left
  change M*p≤(i+1)*q at right
  apply mediant_floor (p:=p) (oriented n i rev.1)
  · change v.a*q < v.b*p
    apply Nat.lt_of_mul_lt_mul_left (a:=M)
    nlinarith only [Nat.mul_lt_mul_of_pos_right A qp,Nat.mul_le_mul_right v.b left]
  · change p*v.d < v.c*q
    apply Nat.lt_of_mul_lt_mul_left (a:=M)
    nlinarith only [Nat.mul_lt_mul_of_pos_right B qp,Nat.mul_le_mul_right v.d right]
def repeatedIndex (B t i:ℕ):ℕ→ℕ
  | 0=>i
  | s+1=>repeatedIndex B t i s*B+t
theorem periodic_numerator (B t i s:ℕ) (bp:0<B) :
    B^s*(i*(B-1)+t)=repeatedIndex B t i s*(B-1)+t:=by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    rw [pow_succ,repeatedIndex]
    have diff:B-1+1=B:=by omega
    nlinarith only [congrArg (·*B) ih,congrArg (t*·) diff]
theorem repeated_rational (n i k t s:ℕ) (fit:t<2^k) :
    let B:=2^k
    let p:=i*(B-1)+t
    let q:=2^n*(B-1)
    let j:=repeatedIndex B t i s
    j*q≤2^(n+k*s)*p ∧ 2^(n+k*s)*p≤(j+1)*q := by
  let B:=2^k
  have bp:0<B:=Nat.two_pow_pos k
  have h:=periodic_numerator B t i s bp
  change _ ≤ 2^(n+k*s)*_ ∧ 2^(n+k*s)*_≤_
  rw [pow_add,pow_mul]
  change _≤2^n*B^s*_ ∧ 2^n*B^s*_≤_
  rw [Nat.mul_assoc (2^n),h]
  have u:t≤B-1:=by dsimp [B];omega
  constructor
  · nlinarith only [Nat.zero_le (2^n*t)]
  · nlinarith only [Nat.mul_le_mul_left (2^n) u]
theorem repeated_farey_floor {n i k t s:ℕ} (K:0<k) (fit:t<2^k)
    (rev:reversedEdge (n+k*s) (repeatedIndex (2^k) t i s)):
    let v:=mesh (n+k*s) (repeatedIndex (2^k) t i s)
    v.b+v.d≤2^n*(2^k-1):=by
  obtain ⟨l,r⟩:=repeated_rational n i k t s fit
  have big:1<(2:ℕ)^k:=Nat.one_lt_two_pow K.ne'
  exact dyadic_inside_reversal rev (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) l r
end MinkowskiSeparation.MixedGrowth.Chords

-- PeriodicReversalCap
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks
theorem matrix_bits (k t:ℕ) (fit:t<2^k):
    let w:=mat k t
    0<w.a ∧ 0<w.d ∧ (0<w.b ↔ 0<t) ∧ (0<w.c ↔ t+1<2^k):=by
  induction k generalizing t with
  | zero=>
    have a:t=0:=by simpa using fit
    subst t;decide
  | succ k ih=>
    have half:t/2<2^k:=by rw [pow_succ] at fit;omega
    obtain ⟨a,d,b,c⟩:=ih (t/2) half
    rw [mat,pow_succ]
    split <;> rename_i h
    · simp only [Mtx.goL]
      omega
    · simp only [Mtx.goR]
      omega
theorem matrix_double {k t:ℕ} (mix:0<t ∧ t+1<2^k) (b d:ℕ):
    let v:=(mat k t).act (b,d)
    2*(b+d)≤v.1+v.2 := by
  obtain ⟨a,d',B,C⟩:=matrix_bits k t (by omega)
  have b':=B.mpr mix.1
  have c':=C.mpr mix.2
  have gain (x y:ℕ) (xp:0<x):y≤x*y:=Nat.le_mul_of_pos_left _ xp
  dsimp only [Mtx.act]
  linarith only [gain _ b a,gain _ d b',gain _ b c',gain _ d d']
theorem repetition_growth {k t:ℕ} (mix:0<t ∧ t+1<2^k) (n i s:ℕ) :
    let v:=mesh (n+k*s) (repeatedIndex (2^k) t i s)
    2^s*((mesh n i).b+(mesh n i).d) ≤ v.b+v.d := by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    let m:=n+k*s
    let j:=repeatedIndex (2^k) t i s
    have eq:=at_block k m j t (by omega)
    rw [Nat.mul_comm (2^k) j] at eq
    have l:=congrArg Prod.fst eq
    have r:=congrArg Prod.snd eq
    change (mesh (m+k) (j*2^k+t)).b=((mat k t).act ((mesh m j).b,(mesh m j).d)).1 at l
    change (mesh (m+k) (j*2^k+t)).d=((mat k t).act ((mesh m j).b,(mesh m j).d)).2 at r
    have growth:=matrix_double mix (mesh m j).b (mesh m j).d
    change 2^s*((mesh n i).b+(mesh n i).d)≤(mesh m j).b+(mesh m j).d at ih
    dsimp only
    rw [show n+k*(s+1)=m+k by dsimp[m];ring,repeatedIndex]
    change 2^(s+1)*_≤(mesh (m+k) (j*2^k+t)).b+(mesh (m+k) (j*2^k+t)).d
    rw [l,r,pow_succ]
    linarith only [growth,ih]
theorem mixed_period_cap {n i k t s:ℕ} (mix:0<t ∧ t+1<2^k)
    (rev:reversedEdge (n+k*s) (repeatedIndex (2^k) t i s)) : s+1 < n+k := by
  have K:0<k:=by
    cases k with
    | zero=>simp at mix
    | succ k=>omega
  have upper:=repeated_farey_floor K (by omega) rev
  have lower:=repetition_growth mix n i s
  dsimp only at upper lower
  have growth:2≤(mesh n i).b+(mesh n i).d:=by
    have a:0<(mesh n i).b:=positive ..
    have b:0<(mesh n i).d:=positive ..
    omega
  have rhs:2^n*(2^k-1)<2^(n+k):=by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by have:=Nat.two_pow_pos k;omega) (Nat.two_pow_pos _)
  have left:2^(s+1)≤2^s*((mesh n i).b+(mesh n i).d):=by rw [pow_succ];exact Nat.mul_le_mul_left _ growth
  have lt:=left.trans_lt (lower.trans_lt (upper.trans_lt rhs))
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) h)) lt
end MinkowskiSeparation.MixedGrowth.Chords

-- FiveBlockRigidity
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks
theorem five_coefficients (t:Fin 32) :
    let w:=mat 5 t
    (t.val≠31 → w.a≤5*w.c ∧ w.a+w.b≤4*w.c+5*w.d ∧ w.b≤4*w.d) ∧
    (t.val≠0 → w.c≤4*w.a ∧ w.c+w.d≤5*w.a+4*w.b ∧ w.d≤5*w.b) := by
  revert t;decide +kernel
theorem five_ratios (t:ℕ) (size:t<32) (x y:ℕ):
    let v:=(mat 5 t).act (x,y)
    (t≠31 → (x+y)*v.1 ≤ (5*x+4*y)*v.2) ∧
    (t≠0 → (x+y)*v.2 ≤ (4*x+5*y)*v.1) := by
  obtain ⟨l,r⟩:=five_coefficients ⟨t,size⟩
  dsimp only [Mtx.act]
  constructor
  · intro h;obtain ⟨a,b,c⟩:=l h
    nlinarith only [Nat.mul_le_mul_right (x^2) a,Nat.mul_le_mul_right (x*y) b,Nat.mul_le_mul_right (y^2) c]
  · intro h;obtain ⟨a,b,c⟩:=r h
    nlinarith only [Nat.mul_le_mul_right (x^2) a,Nat.mul_le_mul_right (x*y) b,Nat.mul_le_mul_right (y^2) c]
theorem rigidity_algebra {U x y A B:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (xp:0<x) (yp:0<y) (ap:0<A) (bp:0<B)
    (initial:x < U*y) (prior:(x+y)*A≤(5*x+4*y)*B) (final:5*A+B < U*A):False:=by
  have c1:(5*x+4*y)*(U+1)<(5*U+4)*(x+y):=by linarith only [initial]
  have c2:=mul_lt_mul_of_pos_right c1 bp
  have c3:=mul_le_mul_of_nonneg_right prior (show 0≤U+1 by linarith)
  have positive:0<x+y:=by positivity
  have bound:(U+1)*A < (5*U+4)*B:=by
    apply lt_of_mul_lt_mul_left (a:=x+y) _ positive.le
    nlinarith only [c2,c3]
  have f:B<(U-5)*A:=by linarith only [final]
  have strict:=mul_lt_mul_of_pos_left f (show 0<5*U+4 by linarith)
  nlinarith only [bound,strict,mul_le_mul_of_nonneg_right cut ap.le]
def narrowRatio (U:ℝ) (n i:ℕ):Prop :=
  ((mesh n i).b:ℝ) < U*(mesh n i).d ∧ ((mesh n i).d:ℝ) < U*(mesh n i).b
def fivePack (side:Bool) (i:ℕ):ℕ:=32*i+if side then 31 else 0
theorem force_prior_five {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (n i t:ℕ) (size:t<32) (side:Bool)
    (initial:narrowRatio U n i)
    (final:narrowRatio U (n+5+5) (fivePack side (32*i+t))) :
    32*i+t=fivePack (!side) i := by
  let x:=(mesh n i).b
  let y:=(mesh n i).d
  let j:=32*i+t
  let A:=(mesh (n+5) j).b
  let B:=(mesh (n+5) j).d
  have xp:0<(x:ℝ):=by dsimp[x];exact_mod_cast positive n i
  have yp:0<(y:ℝ):=by dsimp[y];exact_mod_cast positive n (i+1)
  have ap:0<(A:ℝ):=by dsimp[A];exact_mod_cast positive (n+5) j
  have bp:0<(B:ℝ):=by dsimp[B];exact_mod_cast positive (n+5) (j+1)
  have matEq :=at_block 5 n i t size
  change (A,B)=(mat 5 t).act (x,y) at matEq
  have geom:=five_ratios t size x y
  dsimp only at geom
  rw [←matEq] at geom
  obtain ⟨L,R⟩:=initial
  cases side with
  | false=>
    by_contra ne
    have miss:t≠31:=by intro v;subst t;simp [fivePack] at ne
    have prior:(x+y:ℝ)*A≤(5*x+4*y)*B:=by exact_mod_cast geom.1 miss
    obtain ⟨x0,y0⟩:=MinkowskiSeparation.RunGrowth.zeros (n+5) j 5
    have idx:fivePack false (32*i+t)=j*2^5:=by simp [fivePack,j,Nat.mul_comm]
    rw [idx] at final
    have f:=final.2;rw [x0,y0] at f;push_cast at f
    exact rigidity_algebra cut big xp yp ap bp L prior f
  | true=>
    by_contra ne
    have miss:t≠0:=by intro v;subst t;simp [fivePack] at ne
    have prior:(y+x:ℝ)*B≤(5*y+4*x)*A:=by
      rw [add_comm (y:ℝ) x,add_comm (5*(y:ℝ)) (4*x)]
      exact_mod_cast geom.2 miss
    obtain ⟨x0,y0⟩:=MinkowskiSeparation.RunGrowth.ones (n+5) j 5
    have idx:fivePack true (32*i+t)=j*2^5+(2^5-1):=by simp [fivePack,j,Nat.mul_comm]
    rw [idx] at final
    have f:=final.1;rw [x0,y0] at f;push_cast at f
    exact rigidity_algebra cut big yp xp bp ap R prior f
end MinkowskiSeparation.MixedGrowth.Chords

-- RecurrentFiveShears
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth
theorem five_suffix (bit:Bool) (r:ℕ) (rs:List ℕ) (many:5≤r) :
    let j:=index bit (r::rs)
    j=(j/32)*32 ∨ j=(j/32)*32+31 := by
  let k:=2^(r-5)
  have kpos:0<k:=Nat.two_pow_pos _
  have power:2^r=32*k:=by dsimp [k];rw [←show (2:ℕ)^5=32 by decide,←pow_add];congr 1;omega
  cases bit <;> simp only [index,Bool.not_false,Bool.not_true,Bool.true_eq,Bool.false_eq_true,if_true,if_false,Nat.add_zero,power]
  · left; rw [show index true rs*(32*k)=32*(index true rs*k) by ring];omega
  · right; rw [show index false rs*(32*k)=32*(index false rs*k) by ring];omega
theorem five_prefix (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r) {T:ℕ} (many:T < long rs) :
    ∃ m j, T < m ∧ m≤rs.sum ∧ index bit rs/2^(rs.sum-m)=j ∧
      (j=(j/32)*32 ∨ j=(j/32)*32+31) := by
  induction rs generalizing bit with
  | nil=>simp [long] at many
  | cons r rs ih=>
    have tail:∀ u∈rs,0<u:=fun u h=>pos u (by simp [h])
    by_cases big:5≤r
    · have mass:long (r::rs)≤(r::rs).sum:=by have:=split_digits (r::rs);omega
      exact ⟨_,_,many.trans_le mass,le_rfl,by simp,five_suffix bit r rs big⟩
    · have same:long (r::rs)=long rs:=by simp [long,show r≤4 by omega]
      obtain ⟨m,j,late,early,par,hit⟩:=ih (!bit) tail (same ▸ many)
      refine ⟨m,j,late,by simp only [List.sum_cons];omega,?_,hit⟩
      rw [show (r::rs).sum-m=r+(rs.sum-m) by simp only [List.sum_cons];omega,
        pow_add,←Nat.div_div_eq_div_mul,run_parent,par]
theorem recurrent_five_block {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ h u v, T < n+h ∧ u=descent n i h ∧ v=descent n i (h+5) ∧
      (v=u*32 ∨ v=u*32+31) := by
  let N:=6300+101*(n+T+6)
  let H:=max n T+5
  have large:H*100 < N:=by dsimp [H,N];omega
  let k:=N-n
  have lev:n+k=N:=by dsimp [k,N];omega
  have row:reversedEdge N (descent n i k):=lev ▸ descent_reversed rev k
  obtain ⟨bit,rs,pos,len,code⟩:=represent N _ row.1
  have mn:=minimum rs bit pos
  rw [len,code] at mn
  have area:=reversed_edge_area row
  let v:=mesh N (descent n i k)
  change v.b*v.d+_+_ ≤ 2^N at area
  have sq:(min v.b v.d)^2≤v.b*v.d:=by
    rw [pow_two];exact Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have low:(den rs).2^2 ≤ 4*2^rs.sum:=by rw [←mn,len];change min v.b v.d^2≤_;omega
  have mass:=explicit_threshold pos (by dsimp [N] at len;omega) low
  obtain ⟨m,j,late,stop,parent,hit⟩:=five_prefix rs bit pos (T:=H) (by omega)
  rw [len,code] at parent
  let h:=m-n-5
  have eq:n+h+5=m:=by dsimp [h,H] at *;omega
  have total:h+5+(N-m)=k:=by dsimp [h,k];omega
  have idx:descent n i (h+5)=j:=by
    have c:=descent_parent n i (h+5) (N-m)
    rw [total] at c
    exact c.symm.trans parent
  have prev:=descent_parent n i h 5
  rw [idx] at prev
  change j/32=descent n i h at prev
  exact ⟨h,_,_,by dsimp [H] at late;omega,prev,idx.symm,hit⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- DescendingPeriodicBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
theorem back_five {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (n i k:ℕ) (side:Bool) (early:narrowRatio U (n+k) (descent n i k))
    (late:narrowRatio U (n+k+10) (descent n i (k+10)))
    (block:descent n i (k+10)=fivePack side (descent n i (k+5))) :
    descent n i (k+5)=fivePack (!side) (descent n i k) := by
  let d:=descent n i
  let t:=d (k+5)%32
  have parent:d (k+5)/32=d k:=descent_parent n i k 5
  have idx:32*d k+t=d (k+5):=by rw [←parent];exact Nat.div_add_mod _ _
  have last:narrowRatio U (n+k+5+5) (fivePack side (32*d k+t)):=by
    rw [idx,←block];exact late
  rw [show descent n i (k+5)=32*d k+t from idx.symm]
  exact force_prior_five cut big (n+k) (d k) t (Nat.mod_lt _ (by decide)) side early last
def pairedBlock (side:Bool):ℕ:=if side then 992 else 31
theorem pair_pack (side:Bool) (i:ℕ):fivePack (!side) (fivePack side i)=1024*i+pairedBlock side := by
  cases side <;> simp [fivePack,pairedBlock] <;> omega
theorem rigid_prefix {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (n i base s:ℕ) (side:Bool)
    (stay:∀ k:ℕ,base≤k → narrowRatio U (n+k) (descent n i k))
    (block:descent n i (base+10*s+5)=fivePack side (descent n i (base+10*s))) :
    descent n i (base+10*s)=repeatedIndex 1024 (pairedBlock side) (descent n i base) s := by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    let a:=base+10*s
    have split_:base+10*(s+1)=a+10:=by dsimp[a];omega
    rw [split_] at block ⊢
    have S (k:ℕ) (ge:base≤k):narrowRatio U (n+k+10) (descent n i (k+10)):=by
      simpa only [Nat.add_assoc] using stay (k+10) (by omega)
    have B:descent n i (a+5+10)=fivePack side (descent n i (a+5+5)):=by
      simpa only [show a+5+10=a+10+5 by omega,show a+5+5=a+10 by omega] using block
    have back:=back_five cut big n i (a+5) side (stay _ (by dsimp[a];omega)) (S _ (by dsimp[a];omega)) B
    rw [show a+5+5=a+10 by omega] at back
    have twice:=back_five cut big n i a (!side) (stay _ (by dsimp[a];omega)) (S _ (by dsimp[a];omega)) back
    rw [Bool.not_not] at twice
    have prev:=ih twice
    change descent n i a=_ at prev
    rw [back,twice,pair_pack,prev,repeatedIndex,Nat.mul_comm 1024]
theorem recurrent_wide_ratio {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U) {n i:ℕ}
    (rev:reversedEdge n i) (T:ℕ):
    ∃ k:ℕ, T < n+k ∧ ¬narrowRatio U (n+k) (descent n i k) := by
  by_contra! stay
  obtain ⟨h,u,v,late,rfl,rfl,ending⟩:=recurrent_five_block rev (12*(n+T+20))
  obtain ⟨side,block⟩:∃ side:Bool,descent n i (h+5)=fivePack side (descent n i h):=by
    rcases ending with L|R
    · exact ⟨false,by simpa [fivePack,Nat.mul_comm] using L⟩
    · exact ⟨true,by simpa [fivePack,Nat.mul_comm] using R⟩
  let base:=T+1+(h-(T+1))%10
  let s:=(h-(T+1))/10
  have eq:base+10*s=h:=by dsimp [base,s];omega
  have bound:n+base+10 ≤ s+1:=by dsimp[base,s];omega
  have low:∀ k:ℕ,base≤k → narrowRatio U (n+k) (descent n i k):=by
    intro k hk;exact stay k (by dsimp[base] at hk;omega)
  have final:=rigid_prefix cut big n i base s side low (by rwa [eq])
  rw [eq] at final
  have actual:reversedEdge ((n+base)+10*s) (repeatedIndex (2^10) (pairedBlock side) (descent n i base) s):=by
    rw [Nat.add_assoc,eq]
    rw [show (2:ℕ)^10=1024 by decide,←final]
    exact descent_reversed rev h
  have mix:0<pairedBlock side ∧ pairedBlock side+1<(2:ℕ)^10:=by cases side <;> decide
  have cap:=mixed_period_cap mix actual
  omega
end MinkowskiSeparation.MixedGrowth.Chords

-- RigidityThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set
noncomputable def criticalRatio:ℝ:=(11+Real.sqrt 226)/5
theorem ratio_polynomial : 5*criticalRatio^2=22*criticalRatio+21 ∧ 5<criticalRatio := by
  have e:=Real.sq_sqrt (show (0:ℝ)≤226 by norm_num)
  have pos:=Real.sqrt_nonneg (226:ℝ)
  unfold criticalRatio
  constructor
  · nlinarith only [e]
  · nlinarith only [e,pos]
end MinkowskiSeparation.MixedGrowth.Chords

-- IntegerRigidityThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def wideInteger (n i:ℕ):Prop :=
  let v:=mesh n i
  let X:=max v.b v.d
  let Y:=min v.b v.d
  22*X*Y+21*Y^2≤5*X^2
theorem wide_scalar {x y:ℝ} (xp:0<x) (yp:0<y):
    criticalRatio*y≤x ↔ 22*x*y+21*y^2≤5*x^2 := by
  obtain ⟨eq,big⟩:=ratio_polynomial
  have co:0<5*x+(5*criticalRatio-22)*y:=by
    have h:0<5*criticalRatio-22:=by linarith only [big]
    positivity
  have id:(x-criticalRatio*y)*(5*x+(5*criticalRatio-22)*y)
      =5*x^2-22*x*y-21*y^2:=by linear_combination -(y^2)*eq
  constructor
  · intro h;have s:=mul_nonneg (sub_nonneg.mpr h) co.le;linarith only [s,id]
  · intro h;by_contra! g
    have s:=mul_neg_of_neg_of_pos (sub_neg.mpr g) co;linarith only [s,id,h]
theorem wide_integer_iff (n i:ℕ):wideInteger n i ↔ ¬narrowRatio criticalRatio n i := by
  let b:=(mesh n i).b
  let d:=(mesh n i).d
  have bp:0<(b:ℝ):=by dsimp[b];exact_mod_cast positive n i
  have dp:0<(d:ℝ):=by dsimp[d];exact_mod_cast positive n (i+1)
  change 22*max b d*min b d+21*(min b d)^2≤5*(max b d)^2 ↔ ¬((b:ℝ)<criticalRatio*d ∧ (d:ℝ)<criticalRatio*b)
  have big:1 < criticalRatio:=by linarith only [ratio_polynomial.2]
  rcases le_total b d with h|h
  · rw [max_eq_right h,min_eq_left h]
    have bd:(b:ℝ)≤d:=by exact_mod_cast h
    have small:(b:ℝ)<criticalRatio*d:=by nlinarith only [bd,mul_pos (sub_pos.mpr big) dp]
    simp only [small,true_and,not_lt]
    rw [wide_scalar dp bp]
    exact_mod_cast Iff.rfl
  · rw [max_eq_left h,min_eq_right h]
    have db:(d:ℝ)≤b:=by exact_mod_cast h
    have small:(d:ℝ)<criticalRatio*b:=by nlinarith only [db,mul_pos (sub_pos.mpr big) bp]
    simp only [small,and_true,not_lt]
    rw [wide_scalar bp dp]
    exact_mod_cast Iff.rfl
theorem recurrent_integer_ratio {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ m u:ℕ,T < m ∧ reversedEdge m u ∧ wideInteger m u:=by
  obtain ⟨eq,big⟩:=ratio_polynomial
  obtain ⟨k,late,wide⟩:=recurrent_wide_ratio eq.le big rev T
  exact ⟨_,_,late,descent_reversed rev k,(wide_integer_iff ..).mpr wide⟩
end MinkowskiSeparation.MixedGrowth.Chords
namespace RecurringRow
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem eq_row (n j:ℕ) : V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
def E (n i:ℕ):Prop:=i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
theorem eq_edge (n i:ℕ):E n i ↔ MinkowskiSeparation.MixedGrowth.Chords.reversedEdge n i:=by
  simp only [E,eq_row,MinkowskiSeparation.MixedGrowth.Chords.reversedEdge]
end RecurringRow
open MinkowskiSeparation.MixedGrowth.Chords
namespace RecurringRow
def W:=fun (n i:ℕ)=>let X:=max (V n i).2 (V n (i+1)).2;let Y:=min (V n i).2 (V n (i+1)).2;22*X*Y+21*Y^2≤5*X^2
theorem eq_wide (n i:ℕ):W n i ↔ wideInteger n i := by simp only [W,wideInteger,eq_row,MinkowskiSeparation.mesh]
end RecurringRow

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  change ∀ n i:ℕ,RecurringRow.E n i → ∀ T:ℕ,∃ m u:ℕ,T < m ∧ RecurringRow.E m u ∧ RecurringRow.W m u
  simp only [RecurringRow.eq_edge,RecurringRow.eq_wide]
  exact fun _ _ rev T=>recurrent_integer_ratio rev T
