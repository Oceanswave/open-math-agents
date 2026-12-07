import OMAReductions.R_oeis_a048820_R1_H3_R11_H1_R1_H1_R1

/-! The integer continuant potential implies a strict density bound for long binary runs on every surviving low-denominator word. The bounded-partial-quotient criterion is due to Dushistova and Moshchevitin. Credit: @Oceanswave. -/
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
end MinkowskiLocalSlopes.Mesh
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
/-! A quantitative continuant estimate for partial quotients in {1,2,3,4}.
The bounded-by-four derivative criterion is due to Dushistova and Moshchevitin.
The four linear forms below also keep a lower bound when longer runs intervene. -/
namespace MinkowskiSeparation.RunGrowth

def potential (Q P:ℕ) := min (26562500000*Q+21562500000*P)
  (min (26682265050*Q+20329344800*P)
  (min (28867669616*Q+9021146755*P) (30618750000*Q+7100000000*P)))

private theorem one_run {r Q P:ℕ} (pos:0<r) (short:r ≤ 4) (ord:P ≤ Q) :
    71^r*potential Q P ≤ 50^r*potential (r*Q+P) Q:=by
  interval_cases r <;> simp only [potential] <;> norm_num <;> omega

private theorem monotone {Q P A B:ℕ} (h:Q ≤ A) (g:P ≤ B) : potential Q P ≤ potential A B:=by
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
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.RunGrowth
private theorem stretch (bit:Bool) (r:ℕ) (rs:List ℕ) :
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

theorem low_den_long (K:ℕ) : ∃ N:ℕ,∀ rs:List ℕ,(∀ r∈rs,0<r) → N ≤ rs.sum →
    (den rs).2^2 ≤ K*2^rs.sum → rs.sum < 100*long rs:=by
  have gt:1 < rate:=by norm_num [rate]
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt ((81*(K:ℝ))^100) gt
  refine ⟨N,?_⟩
  intro rs pos early slow
  by_contra! few
  exact (not_lt_of_ge ((pow_le_pow_right₀ gt.le early).trans (density_budget pos slow few))) hN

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

namespace MinkowskiSeparation.RunGrowth
open MinkowskiLocalSlopes.Mesh
private theorem packed (rs:List ℕ) :
    rs.foldr (fun r (p:ℕ×ℕ)=>(p.2*2^r,p.1*2^r+(2^r-1))) (0,0)=(index false rs,index true rs):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp [List.foldr,ih,index]

private theorem filtered (rs:List ℕ) : (rs.filter (fun r=>4<r)).sum=long rs:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    by_cases le:r≤4
    · simp [le,not_lt.mpr le,long,ih]
    · simp [le,lt_of_not_ge le,long,ih]

private theorem unique_vertices {V:ℕ→ℕ→ℕ×ℕ} (h:((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧ (∀ n i,V (n+1) (2*i)=V n i) ∧
    (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2)))) (n i:ℕ) : V n i=vertex n i := by
  obtain ⟨zero,even,odd⟩:=h
  induction n generalizing i with
  | zero=>exact zero i
  | succ n ih=>
    by_cases bit : i%2=0
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j:=⟨i/2,by omega⟩
      rw [even,even_vertex,ih]
    · obtain ⟨j,rfl⟩:∃ j:ℕ,i=2*j+1:=⟨i/2,by omega⟩
      rw [odd,odd_vertex,ih,ih];rfl


theorem heavy_shell_evidence : OMA.R_oeis_a048820_R1_H3_R11_H1_R1_H1_R1.H2:=by
  intro V law e large
  dsimp only
  intro i hi small
  have eq:V=vertex:=by funext n j;exact unique_vertices law n j
  subst V
  let n:=2*e
  obtain ⟨bit,rs,pos,len,code⟩:=represent n i hi
  have floor:=minimum rs bit pos
  rw [len,code] at floor
  have z:(den rs).2^2≤4*2^rs.sum:=by
    rw [len,←floor]
    have h:min (mesh n i).b (mesh n i).d < 2^(e+1):=small
    have upper:=(Nat.pow_le_pow_left h.le 2)
    have id:(2^e:ℕ)^2=2^n:=by rw [←pow_mul];congr 1;dsimp [n];omega
    rw [pow_succ 2 e,mul_pow,id] at upper
    omega
  have count:=explicit_threshold pos (by dsimp [n] at len;omega) z
  refine ⟨bit,rs,pos,len,?_,?_⟩
  · simp only [packed]
    cases bit <;> exact code
  · rw [filtered];dsimp only [n] at len;omega
end MinkowskiSeparation.RunGrowth
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R11_H1_R1_H1_R1.H2:=MinkowskiSeparation.RunGrowth.heavy_shell_evidence
