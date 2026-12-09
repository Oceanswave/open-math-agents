import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic.Eval
open private OMA.R_oeis_a048820_R1.right_branch from OMAReductions.R_oeis_a048820_R1
open private OMA.R_oeis_a048820_R1.branch_value OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1

/-! A common binary prefix for all lower fixed points. A short schedule reconstructs every Farey jump from its starting endpoints. Crossing parametrization by @julianibarz. Credit: @Oceanswave. -/
/-! Integer-coordinate certificates for the surviving Stern–Brocot intervals. Credit: @Oceanswave. -/


namespace MinkowskiMidpoints

structure Cell where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  deriving DecidableEq, Repr

def left (u : Cell) : Cell := ⟨u.a,u.b,u.a+u.c,u.b+u.d,2*u.j⟩
def right (u : Cell) : Cell := ⟨u.a+u.c,u.b+u.d,u.c,u.d,2*u.j+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.j*(12*u.d-5*u.c) ≤ 2^n*(4*u.d+u.c) ∧
    2^n*(4*u.b+u.a) ≤ (u.j+1)*(12*u.b-5*u.a))

def live : ℕ → List Cell
  | 0 => [⟨0,1,1,1,0⟩]
  | n+1 => ((live n).flatMap fun u => [left u,right u]).filter (possible (n+1))


private theorem shape (n : ℕ) {u : Cell} (hu : u∈live n) :
    u.b ≤ Nat.fib (n+2) ∧ u.d ≤ Nat.fib (n+2) ∧
    u.b+u.d ≤ Nat.fib (n+3) ∧ 0<u.b ∧ 0<u.d ∧ u.a≤u.b ∧ u.c≤u.d := by
  induction n generalizing u with
  | zero =>
    simp [live] at hu
    subst u
    decide
  | succ n ih =>
    obtain ⟨v,hv,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
    obtain ⟨hb,hd,hs,bp,dp,ab,cd⟩ := ih hv
    have fib : Nat.fib (n+1+3)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two
    have grow : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [left,right] <;> simp only [show n+1+2=n+3 by omega] <;> omega

end MinkowskiMidpoints


namespace MinkowskiMidpoints

structure Residual where
  t : ℤ
  u : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq, Repr

def coordinates (n : ℕ) (v : Cell) : Residual :=
  let t : ℤ := 12*v.b-5*v.a
  let u : ℤ := 12*v.d-5*v.c
  ⟨t,u,v.j*t-2^n*(4*v.b+v.a),v.j*u-2^n*(4*v.d+v.c)⟩

def leftR (v : Residual) : Residual := ⟨v.t,v.t+v.u,2*v.d,2*(v.d+v.e)⟩
def rightR (v : Residual) : Residual := ⟨v.t+v.u,v.u,2*(v.d+v.e)+v.t+v.u,2*v.e+v.u⟩
def keepR (v : Residual) := decide (v.e≤0 ∧ 0≤v.d+v.t)

theorem left_coords (n : ℕ) (v : Cell) : coordinates (n+1) (left v)=leftR (coordinates n v) := by
  dsimp [coordinates,left,leftR];push_cast;rw [pow_succ]
  congr 1 <;> ring

theorem right_coords (n : ℕ) (v : Cell) : coordinates (n+1) (right v)=rightR (coordinates n v) := by
  dsimp [coordinates,right,rightR];push_cast;rw [pow_succ]
  congr 1 <;> ring

theorem possible_coords (n : ℕ) (v : Cell) (ab : v.a≤v.b) (cd : v.c≤v.d) :
    possible n v=keepR (coordinates n v) := by
  dsimp [possible,coordinates,keepR]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  zify [show 5*v.c≤12*v.d by omega,show 5*v.a≤12*v.b by omega]
  constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> nlinarith

def tickR (xs : List Residual) :=
  (xs.flatMap fun v =>[leftR v,rightR v]).filter keepR

def rowsR : ℕ → List Residual
  | 0 => [⟨12,7,-4,-5⟩]
  | n+1 => tickR (rowsR n)


private theorem one_coords (n : ℕ) {v : Cell} (hv : v∈live n) :
    (([left v,right v].filter (possible (n+1))).map (coordinates (n+1)))=
    [leftR (coordinates n v),rightR (coordinates n v)].filter keepR := by
  obtain ⟨_,_,_,_,_,ab,cd⟩ := MinkowskiMidpoints.shape n hv
  have l := possible_coords (n+1) (left v) (by simpa [left] using ab)
    (by dsimp [left];omega)
  have r := possible_coords (n+1) (right v) (by dsimp [right];omega)
    (by simpa [right] using cd)
  rw [left_coords] at l;rw [right_coords] at r
  cases hl : possible (n+1) (left v) <;> cases hr : possible (n+1) (right v) <;>
    simp only [List.filter_cons,List.filter_nil,←l,←r,hl,hr,Bool.false_eq_true,if_false,if_true,
      List.map_cons,List.map_nil,left_coords,right_coords]

theorem residual_eq (n : ℕ) : (live n).map (coordinates n)=rowsR n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have push (xs : List Cell) (sub : ∀ x∈xs, x∈live n) :
        (((xs.flatMap (fun v => [left v,right v])).filter (possible (n+1))).map (coordinates (n+1)))=
          tickR (xs.map (coordinates n)) := by
      induction xs with
      | nil => rfl
      | cons v vs rest =>
        have entry := one_coords n (sub _ List.mem_cons_self)
        have tail := rest (fun t ht => sub t (List.mem_cons_of_mem _ ht))
        simpa only [tickR,List.flatMap_cons,List.filter_append,List.map_append,List.map_cons] using
          (congrArg₂ (·++·) entry tail)
    change _=tickR (rowsR n)
    rw [←ih]
    exact push (live n) (fun _ h => h)

end MinkowskiMidpoints

namespace MinkowskiMidpoints

abbrev Tup := ℕ × ℕ × ℕ × ℕ × ℕ

def pack (u : Cell) : Tup := (u.a,u.b,u.c,u.d,u.j)

theorem pack_inj : Function.Injective pack := by
  intro u v h;cases u;cases v;simp_all [pack]

def children : Tup → List Tup := fun (a,b,c,d,j) =>
  [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]
def keep (n : ℕ) : Tup → Bool := fun (a,b,c,d,j) =>
  decide (j*(12*d-5*c) ≤ 2^n*(4*d+c) ∧ 2^n*(4*b+a) ≤ (j+1)*(12*b-5*a))
def tupleLayer : ℕ → List Tup := Nat.rec [(0,1,1,1,0)]
  (fun n prev => (prev.flatMap children).filter (keep (n+1)))

private theorem map_step (n : ℕ) (xs : List Cell) :
    (((xs.flatMap fun u => [left u,right u]).filter (possible n)).map pack)=
      ((xs.map pack).flatMap children).filter (keep n) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.map_cons,ih]
    congr 1
    change ([left u,right u].filter (possible n)).map pack=[pack (left u),pack (right u)].filter (keep n)
    have eq (v : Cell) : keep n (pack v)=possible n v := rfl
    cases x : possible n (left u) <;> cases y : possible n (right u) <;>
      simp only [List.filter_cons,List.filter_nil,eq,x,y,Bool.false_eq_true,if_false,if_true,List.map_nil,List.map_cons]


theorem tuple_layer_eq (n : ℕ) : (live n).map pack=tupleLayer n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((live n).flatMap fun u => [left u,right u]).filter (possible (n+1))).map pack=
      ((tupleLayer n).flatMap children).filter (keep (n+1))
    rw [←ih,map_step]

theorem member_pack {n : ℕ} {u : Cell} : pack u∈tupleLayer n ↔ u∈live n := by
  rw [←tuple_layer_eq,List.mem_map]
  exact ⟨fun ⟨v,h,e⟩ => pack_inj e ▸ h,fun h => ⟨u,h,rfl⟩⟩

end MinkowskiMidpoints

-- Credit: @Oceanswave.
-- The compactness argument for the range comes from the project's proof of R1.H2.
namespace CapturedTuple
open Set OMA.S_oeis_a048820
private lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩


abbrev Cell := ℕ × ℕ × ℕ × ℕ × ℕ

def left (u : Cell) : Cell := ⟨u.1,u.2.1,u.1+u.2.2.1,u.2.1+u.2.2.2.1,2*u.2.2.2.2⟩
def right (u : Cell) : Cell := ⟨u.1+u.2.2.1,u.2.1+u.2.2.2.1,u.2.2.1,u.2.2.2.1,2*u.2.2.2.2+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.2.2.2.2*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) ∧
    2^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1))

def live : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))

def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z

private theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (∃ t ∈ Icc (0:ℝ) 1, z*(1+t)=t ∧ 2*f z=f t) ∨
    (∃ t ∈ Icc (0:ℝ) 1, z*(2-t)=1 ∧ 2*f z=1+f t) := by
  have lower (v : ℝ) (h : v ∈ Icc (0:ℝ) (1/2)) :
      ∃ t ∈ Icc (0:ℝ) 1, v*(1+t)=t ∧ 2*f v=f t := by
    have hpos : 0<1-v := by linarith [h.2]
    let t := v/(1-v)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hpos.le,
      (div_le_one hpos).2 (by linarith [h.2])⟩
    have mult : t*(1-v)=v := div_mul_cancel₀ _ hpos.ne'
    have prod : v*(1+t)=t := by nlinarith
    have back : t/(1+t)=v := (div_eq_iff (by linarith [ht.1])).2 prod.symm
    have hv := hf.2.2.2.2 t ht
    rw [back] at hv
    exact ⟨t,ht,prod,by linarith⟩
  by_cases h : z≤1/2
  · exact Or.inl (lower z ⟨hz.1,h⟩)
  · obtain ⟨t,ht,prod,value⟩ := lower (1-z) ⟨by linarith [hz.2],by linarith⟩
    exact Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      by nlinarith,by linarith [hf.2.2.2.1 z hz,hf.2.2.2.1 t ht]⟩

private theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} {n : ℕ} {u : Cell} (h : encodes f x n u) :
    encodes f x (n+1) (left u) ∨ encodes f x (n+1) (right u) := by
  obtain ⟨hb,hd,ha,hc,ordered,z,hz,bal,value⟩ := h
  rcases splitParam f hf z hz with ⟨t,ht,prod,out⟩|⟨t,ht,prod,out⟩
  · left
    refine ⟨hb,by dsimp [left];omega,ha,Nat.add_le_add ha hc,?_,t,ht,?_,?_⟩
    · dsimp [left]; nlinarith
    · dsimp [left]; push_cast
      linear_combination (1+t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [left]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
  · right
    refine ⟨by dsimp [right];omega,hd,Nat.add_le_add ha hc,hc,?_,t,ht,?_,?_⟩
    · dsimp [right]; nlinarith
    · dsimp [right]; push_cast
      linear_combination (2-t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [right]; push_cast; rw [pow_succ]
      linear_combination 2*value + out

private theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
    (h : encodes f x n u) : (u.1:ℝ) ≤ x*u.2.1 ∧ x*u.2.2.2.1 ≤ u.2.2.1 := by
  obtain ⟨hb,hd,_,_,order,z,hz,eq,_⟩ := h
  have bp : 0 < (u.2.1:ℝ) := by exact_mod_cast hb
  have dp : 0 < (u.2.2.2.1:ℝ) := by exact_mod_cast hd
  have ord : (u.1:ℝ)*u.2.2.2.1 ≤ (u.2.1:ℝ)*u.2.2.1 := by exact_mod_cast order
  let l : ℝ := u.1-x*u.2.1
  let r : ℝ := u.2.2.1-x*u.2.2.2.1
  have ord' : u.2.2.2.1*l ≤ u.2.1*r := by dsimp [l,r]; nlinarith
  have avg : (1-z)*l+z*r=0 := eq
  have z0 := hz.1
  have z1 := hz.2
  constructor
  · by_contra! lt
    have lp : 0<l := sub_pos.mpr lt
    have rp : 0<r := pos_of_mul_pos_right ((mul_pos dp lp).trans_le ord') bp.le
    by_cases zero : z=0
    · subst z; simp at avg; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne z0 (Ne.symm zero)) rp, mul_nonneg (sub_nonneg.mpr z1) lp.le]
  · by_contra! lt
    have rn : r<0 := sub_neg.mpr lt
    have ln : l<0 := neg_of_mul_neg_right (ord'.trans_lt (mul_neg_of_pos_of_neg bp rn)) dp.le
    by_cases one : z=1
    · subst z; simp at avg; linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne z1 one)) ln,
        mul_nonpos_of_nonneg_of_nonpos z0 rn.le]

private theorem checkPossible {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x))
    {n : ℕ} {u : Cell} (h : encodes f x n u) : possible n u = true := by
  obtain ⟨blo,dhi⟩ := bounds h
  obtain ⟨hb,hd,ha,hc,_,z,hz,_,val⟩ := h
  have pos := (minkRange hf x hx).1
  obtain ⟨flo,fhi⟩ := minkRange hf z hz
  have eq : f x*(12-5*x) = 4+x := (eq_div_iff (show (12:ℝ)-5*x ≠ 0 by linarith [hx.2])).mp cross
  have lb : 4*u.2.1+(u.1:ℝ) ≤ f x*(12*u.2.1-5*u.1) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr blo),congrArg (· * (u.2.1:ℝ)) eq]
  have ub : f x*(12*u.2.2.2.1-5*u.2.2.1) ≤ 4*u.2.2.2.1+(u.2.2.1:ℝ) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr dhi),congrArg (· * (u.2.2.2.1:ℝ)) eq]
  have ba : 5*u.1 ≤ 12*u.2.1 := by omega
  have dc : 5*u.2.2.1 ≤ 12*u.2.2.2.1 := by omega
  have ba' : (0:ℝ) ≤ 12*u.2.1-5*u.1 := sub_nonneg.mpr (by exact_mod_cast ba)
  have dc' : (0:ℝ) ≤ 12*u.2.2.2.1-5*u.2.2.1 := sub_nonneg.mpr (by exact_mod_cast dc)
  have p : (0:ℝ) ≤ 2^n := by positivity
  have low : (u.2.2.2.2:ℝ)*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) := calc
    _ ≤ (2^n*f x)*(12*u.2.2.2.1-5*u.2.2.1) := mul_le_mul_of_nonneg_right (by linarith) dc'
    _ = 2^n*(f x*(12*u.2.2.2.1-5*u.2.2.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ub p
  have high : (2:ℝ)^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1) := calc
    _ ≤ 2^n*(f x*(12*u.2.1-5*u.1)) := mul_le_mul_of_nonneg_left lb p
    _ = (2^n*f x)*(12*u.2.1-5*u.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ba'
  unfold possible
  apply decide_eq_true
  constructor
  · exact_mod_cast (show (u.2.2.2.2:ℝ)*((12*u.2.2.2.1-5*u.2.2.1 : ℕ):ℝ) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) by
      push_cast [Nat.cast_sub dc];exact low)
  · exact_mod_cast (show (2:ℝ)^n*(4*u.2.1+u.1) ≤ ((u.2.2.2.2:ℝ)+1)*((12*u.2.1-5*u.1 : ℕ):ℝ) by
      push_cast [Nat.cast_sub ba];exact high)

theorem crossing_survives {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x)) (n : ℕ) :
    ∃ u ∈ live n, encodes f x n u := by
  induction n with
  | zero =>
    exact ⟨⟨0,1,1,1,0⟩,by simp [live],by
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    rcases u with ⟨a,b,c,d,j⟩
    rcases refineCell hf h with hl|hr
    · exact ⟨left (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hl⟩,hl⟩
    · exact ⟨right (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hr⟩,hr⟩

end CapturedTuple

open CapturedTuple OMA.S_oeis_a048820

theorem CapturedTuple.cover {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Set.Icc 0 1) (hit : f x=(4+x)/(12-5*x)) (n : ℕ) :
    ∃ u∈live n,(u.2.2.2.2:ℝ)≤2^n*f x ∧ 2^n*f x≤u.2.2.2.2+1 := by
  change ∃ u ∈ live n, (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1
  obtain ⟨u,hu,_,_,_,_,_,z,hz,_,eq⟩ := crossing_survives hf hx hit n
  have bound := minkRange hf z hz
  exact ⟨u,hu,by linarith [bound.1],by linarith [bound.2]⟩

/-! Exclusion of fixed points of Minkowski's question mark function on `(0, 5/12]` and `[3/7, 1/2)`. -/

namespace OMA.P_oeis_a048820_R1_H2

open Set OMA.S_oeis_a048820

private lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩

private lemma iter_left {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    f (1 / (b + n)) = f (1 / b) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 0 < b + n := by positivity
    have ht : 1 / (b + n) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hd).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hh := hf.2.2.2.2 _ ht
    have he : (1 / (b + n)) / (1 + 1 / (b + n)) = 1 / (b + (n + 1 : ℕ)) := by
      push_cast; field_simp; ring
    rw [he, ih] at hh
    rw [hh, pow_succ]; ring

private lemma minkSmall {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 4) : f x < x := by
  have hfour : 4 ≤ 1 / x := (le_div_iff₀ hx).2 (by linarith)
  let n := ⌊1 / x - 1⌋₊
  let b : ℝ := 1 / x - n
  have hn : 3 ≤ n := Nat.le_floor (by change (3 : ℝ) ≤ 1 / x - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / x - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / x - 1)]
  have he : b + n = 1 / x := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv := iter_left hf b hb n
  rw [he, one_div_one_div] at hv
  have hpow : ∀ k : ℕ, 3 ≤ k → (k : ℝ) + 2 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : (1 / x) < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  calc f x = f (1 / b) / 2 ^ n := hv
    _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
    _ < x := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hx).mp h2
      linarith

private lemma minkHigh {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx1 : 4 / 9 ≤ x) (hx2 : x < 1 / 2) : x < f x := by
  have h1x : 0 < 1 - x := by linarith
  let v := (1 - 2 * x) / (1 - x)
  have hv_pos : 0 < v := div_pos (by linarith) h1x
  have hv_le : v ≤ 1 / 5 := by
    dsimp [v]; rw [div_le_iff₀ h1x]; linarith
  have hfive : 5 ≤ 1 / v := (le_div_iff₀ hv_pos).2 (by linarith)
  let n := ⌊1 / v - 1⌋₊
  let b : ℝ := 1 / v - n
  have hn : 4 ≤ n := Nat.le_floor (by change (4 : ℝ) ≤ 1 / v - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / v - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / v - 1)]
  have he : b + n = 1 / v := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv_eq := iter_left hf b hb n
  rw [he, one_div_one_div] at hv_eq
  have hpow : ∀ k : ℕ, 4 ≤ k → 2 * (k : ℝ) + 3 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : 2 * (1 / v) - 1 < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hfv_lt : f v < v / (2 - v) := by
    have h2v : 0 < 2 - v := by linarith
    calc f v = f (1 / b) / 2 ^ n := hv_eq
      _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
      _ < v / (2 - v) := by
        rw [div_lt_div_iff₀ h2pos h2v]
        have hmul2 : (2 - v) / v < 2 ^ n := by
          have : (2 - v) / v = 2 * (1 / v) - 1 := by field_simp [hv_pos.ne']
          linarith
        have := (div_lt_iff₀ hv_pos).mp hmul2
        linarith
  have h1v_mem : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL : (1 - v) / (1 + (1 - v)) = x := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have hfx : f x = (1 - f v) / 2 := by
    rw [← hL, hf.2.2.2.2 _ h1v_mem, hf.2.2.2.1 v ⟨by linarith, by linarith⟩]
  have hxv : x = (1 - v) / (2 - v) := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have h2v : 0 < 2 - v := by linarith
  rw [hfx, hxv]
  have h1 : (1 - v / (2 - v)) / 2 = (1 - v) / (2 - v) := by field_simp [h2v.ne']; ring
  linarith

private lemma of_L {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (a / (1 + a)) (b / (1 + b)), f x ∈ Icc (lo / 2) (hi / 2) := by
  intro x hx
  have hx1 : x < 1 := by
    have : b / (1 + b) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith [hb.1]) (by norm_num)]; linarith [hb.2]
    linarith [hx.2]
  have h1x : 0 < 1 - x := by linarith
  let t := x / (1 - x)
  have hta : a ≤ t := by
    dsimp [t]; rw [le_div_iff₀ h1x]
    have h1 := (div_le_iff₀ (by linarith [ha.1] : 0 < 1 + a)).mp hx.1
    linarith
  have htb : t ≤ b := by
    dsimp [t]; rw [div_le_iff₀ h1x]
    have h2 := (le_div_iff₀ (by linarith [hb.1] : 0 < 1 + b)).mp hx.2
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hLt : t / (1 + t) = x := by
    apply (div_eq_iff (by linarith [ht01.1] : 1 + t ≠ 0)).2
    dsimp [t]; field_simp; ring
  have hft := h t ⟨hta, htb⟩
  rw [← hLt, hf.2.2.2.2 t ht01]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩

private lemma of_R {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (1 / (2 - a)) (1 / (2 - b)), f x ∈ Icc ((1 + lo) / 2) ((1 + hi) / 2) := by
  intro x hx
  have h2a : 0 < 2 - a := by linarith [ha.2]
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  let t := 2 - 1 / x
  have hta : a ≤ t := by
    dsimp [t]
    have h1 := (div_le_iff₀ h2a).mp hx.1
    have : 1 / x ≤ 2 - a := (div_le_iff₀ hxpos).mpr (by linarith)
    linarith
  have htb : t ≤ b := by
    dsimp [t]
    have h2 := (le_div_iff₀ h2b).mp hx.2
    have : 2 - b ≤ 1 / x := (le_div_iff₀ hxpos).mpr (by linarith)
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL1t : (1 - t) / (1 + (1 - t)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h1t.1 (by linarith [h1t.1]), (div_le_one (by linarith [h1t.1])).mpr (by linarith)⟩
  have hRt : 1 - (1 - t) / (1 + (1 - t)) = x := by
    dsimp [t]; field_simp [hxpos.ne']; ring
  have hft := h t ⟨hta, htb⟩
  have hfx : f x = (1 + f t) / 2 := by
    rw [← hRt, hf.2.2.2.1 _ hL1t, hf.2.2.2.2 _ h1t, hf.2.2.2.1 t ht01]; ring
  rw [hfx]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩

private lemma band_le {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : hi < a) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).2; linarith [hx.1]

private lemma band_ge {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : b < lo) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).1; linarith [hx.2]

end OMA.P_oeis_a048820_R1_H2

theorem OMA.half_localization : OMA.R_oeis_a048820_R1.H2 := by
  intro f hf x hx hfx
  have h01 := OMA.P_oeis_a048820_R1_H2.minkRange hf
  have hL := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_L hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  have hR := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_R hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  -- Build needed Stern-Brocot intervals
  have iL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), f t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num] using
      hL (by norm_num) (by norm_num) h01
  have iR : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, f t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) h01
  have iLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), f t ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iL
  have iRL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (2 / 3), f t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iL
  have iRR : ∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, f t ∈ Set.Icc (3 / 4 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) iR
  have iLRL : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 5), f t ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRL
  have iLRR : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (1 / 2), f t ∈ Set.Icc (3 / 8 : ℝ) (1 / 2) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iRR
  -- [1/4, 2/7] = LLRL
  have b1 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (2 / 7), f t ∈ Set.Icc (1 / 8 : ℝ) (3 / 16) := by
    simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num,
      show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iLRL
  -- [2/7, 1/3] = LLRR
  have b2 : ∀ t ∈ Set.Icc (2 / 7 : ℝ) (1 / 3), f t ∈ Set.Icc (3 / 16 : ℝ) (1 / 4) := by
    simpa only [show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iLRR
  -- [1/3, 3/8] = LRLL
  have iRLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 5), f t ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
      hR (by norm_num) (by norm_num) iLL
  have b3 : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (3 / 8), f t ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iRLL
  -- [3/8, 5/13] = LRLRL and [5/13, 2/5] = LRLRR
  have iRLRL : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (5 / 8), f t ∈ Set.Icc (5 / 8 : ℝ) (11 / 16) := by
    simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num,
      show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iLRL
  have iRLRR : ∀ t ∈ Set.Icc (5 / 8 : ℝ) (2 / 3), f t ∈ Set.Icc (11 / 16 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iLRR
  have b4 : ∀ t ∈ Set.Icc (3 / 8 : ℝ) (5 / 13), f t ∈ Set.Icc (5 / 16 : ℝ) (11 / 32) := by
    simpa only [show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num, show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num,
      show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num, show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRL
  have b5 : ∀ t ∈ Set.Icc (5 / 13 : ℝ) (2 / 5), f t ∈ Set.Icc (11 / 32 : ℝ) (3 / 8) := by
    simpa only [show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRR
  -- [2/5, 7/17] = LRRLLL and [7/17, 5/12] = LRRLLR
  have iRRLLL : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (7 / 10), f t ∈ Set.Icc (3 / 4 : ℝ) (25 / 32) := by
    have iRLLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 7), f t ∈ Set.Icc (1 / 2 : ℝ) (9 / 16) := by
      have iLLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), f t ∈ Set.Icc (0 : ℝ) (1 / 8) := by
        simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num,
          show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using
          hL (by norm_num) (by norm_num) iLL
      simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num,
        show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num] using
        hR (by norm_num) (by norm_num) iLLL
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLL
  have iLR : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), f t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iR
  have iRRLLR : ∀ t ∈ Set.Icc (7 / 10 : ℝ) (5 / 7), f t ∈ Set.Icc (25 / 32 : ℝ) (13 / 16) := by
    have iRLLR : ∀ t ∈ Set.Icc (4 / 7 : ℝ) (3 / 5), f t ∈ Set.Icc (9 / 16 : ℝ) (5 / 8) := by
      have iLLR : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 3), f t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := by
        simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
          show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
          hL (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
        show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iLLR
    simpa only [show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num, show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num,
      show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num, show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLR
  have b6 : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (7 / 17), f t ∈ Set.Icc (3 / 8 : ℝ) (25 / 64) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLL
  have b7 : ∀ t ∈ Set.Icc (7 / 17 : ℝ) (5 / 12), f t ∈ Set.Icc (25 / 64 : ℝ) (13 / 32) := by
    simpa only [show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num, show (5 / 7 : ℝ) / (1 + 5 / 7) = 5 / 12 by norm_num,
      show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num, show (13 / 16 : ℝ) / 2 = 13 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLR
  -- [3/7, 10/23] = LRRRLLL, [10/23, 7/16] = LRRRLLR, [7/16, 4/9] = LRRRLR
  have iRRRLLL : ∀ t ∈ Set.Icc (3 / 4 : ℝ) (10 / 13), f t ∈ Set.Icc (7 / 8 : ℝ) (57 / 64) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num, show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num,
      show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num, show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLL
  have iRRRLLR : ∀ t ∈ Set.Icc (10 / 13 : ℝ) (7 / 9), f t ∈ Set.Icc (57 / 64 : ℝ) (29 / 32) := by
    simpa only [show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num, show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num,
      show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num, show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLR
  have iRRRLR : ∀ t ∈ Set.Icc (7 / 9 : ℝ) (4 / 5), f t ∈ Set.Icc (29 / 32 : ℝ) (15 / 16) := by
    have iRRLR : ∀ t ∈ Set.Icc (5 / 7 : ℝ) (3 / 4), f t ∈ Set.Icc (13 / 16 : ℝ) (7 / 8) := by
      have iRLR : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (2 / 3), f t ∈ Set.Icc (5 / 8 : ℝ) (3 / 4) := by
        simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
          show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
          hR (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num, show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num,
        show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num, show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iRLR
    simpa only [show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num, show (1 : ℝ) / (2 - 3 / 4) = 4 / 5 by norm_num,
      show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num, show (1 + (7 / 8 : ℝ)) / 2 = 15 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLR
  have b8 : ∀ t ∈ Set.Icc (3 / 7 : ℝ) (10 / 23), f t ∈ Set.Icc (7 / 16 : ℝ) (57 / 128) := by
    simpa only [show (3 / 4 : ℝ) / (1 + 3 / 4) = 3 / 7 by norm_num, show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num,
      show (7 / 8 : ℝ) / 2 = 7 / 16 by norm_num, show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLL
  have b9 : ∀ t ∈ Set.Icc (10 / 23 : ℝ) (7 / 16), f t ∈ Set.Icc (57 / 128 : ℝ) (29 / 64) := by
    simpa only [show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num, show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num,
      show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num, show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLR
  have b10 : ∀ t ∈ Set.Icc (7 / 16 : ℝ) (4 / 9), f t ∈ Set.Icc (29 / 64 : ℝ) (15 / 32) := by
    simpa only [show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num, show (4 / 5 : ℝ) / (1 + 4 / 5) = 4 / 9 by norm_num,
      show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num, show (15 / 16 : ℝ) / 2 = 15 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLR
  -- Exclude all outside (5/12, 3/7)
  constructor
  · by_contra hle; push Not at hle
    by_cases h1 : x ≤ 1 / 4
    · exact absurd hfx (ne_of_lt (OMA.P_oeis_a048820_R1_H2.minkSmall hf x hx.1 h1))
    · by_cases h2 : x ≤ 2 / 7
      · exact OMA.P_oeis_a048820_R1_H2.band_le b1 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 1 / 3
        · exact OMA.P_oeis_a048820_R1_H2.band_le b2 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · by_cases h4 : x ≤ 3 / 8
          · exact OMA.P_oeis_a048820_R1_H2.band_le b3 (by norm_num) x ⟨by linarith, h4⟩ hfx
          · by_cases h5 : x ≤ 5 / 13
            · exact OMA.P_oeis_a048820_R1_H2.band_le b4 (by norm_num) x ⟨by linarith, h5⟩ hfx
            · by_cases h6 : x ≤ 2 / 5
              · exact OMA.P_oeis_a048820_R1_H2.band_le b5 (by norm_num) x ⟨by linarith, h6⟩ hfx
              · by_cases h7 : x ≤ 7 / 17
                · exact OMA.P_oeis_a048820_R1_H2.band_le b6 (by norm_num) x ⟨by linarith, h7⟩ hfx
                · exact OMA.P_oeis_a048820_R1_H2.band_le b7 (by norm_num) x ⟨by linarith, hle⟩ hfx
  · by_contra hge; push Not at hge
    by_cases h1 : x ≤ 10 / 23
    · exact OMA.P_oeis_a048820_R1_H2.band_ge b8 (by norm_num) x ⟨hge, h1⟩ hfx
    · by_cases h2 : x ≤ 7 / 16
      · exact OMA.P_oeis_a048820_R1_H2.band_ge b9 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 4 / 9
        · exact OMA.P_oeis_a048820_R1_H2.band_ge b10 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · exact absurd hfx (ne_of_gt (OMA.P_oeis_a048820_R1_H2.minkHigh hf x (by linarith) hx.2))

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
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
private theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
private theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
  have id : 2*j+1+1=2*(j+1) := by omega
  simp [cell,CapturedTuple.right,even_vertex,odd_vertex,id,add]

theorem cover {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,CapturedTuple.encodes f x n (cell n j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,by
      change CapturedTuple.encodes f x 0 (0,1,1,1,0)
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨j,lt,enc⟩:=ih
    rcases CapturedTuple.refineCell hf enc with lo|hi
    · exact ⟨2*j,by rw [pow_succ];omega,left_child n j ▸ lo⟩
    · exact ⟨2*j+1,by rw [pow_succ];omega,right_child n j ▸ hi⟩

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

theorem locate {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,point n j≤x ∧ x≤point n (j+1) ∧ (j:ℝ)≤(2:ℝ)^n*f x ∧ (2:ℝ)^n*f x≤j+1 := by
  obtain ⟨j,lt,enc⟩:=cover hf hx n
  obtain ⟨lo,hi⟩:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,w,hw,_,e⟩:=enc
  obtain ⟨wl,wr⟩:=CapturedTuple.minkRange hf w hw
  change (2:ℝ)^n*f x=j+f w at e
  have bp : 0<((vertex n j).2:ℝ) := by exact_mod_cast positive n j
  have dp : 0<((vertex n (j+1)).2:ℝ) := by exact_mod_cast positive n (j+1)
  exact ⟨j,lt,(div_le_iff₀ bp).mpr lo,(le_div_iff₀ dp).mpr hi,by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh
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
def Reach (s:Box) := ∃ n i:ℕ,i<2^n ∧ s=mesh n i
theorem root_reach : Reach root := ⟨0,0,by decide,rfl⟩
theorem left_reach {s} (h:Reach s) : Reach s.left := by
  obtain ⟨n,i,hi,rfl⟩:=h
  exact ⟨n+1,2*i,by rw [pow_succ];omega,(mesh_left ..).symm⟩
theorem right_reach {s} (h:Reach s) : Reach s.right := by
  obtain ⟨n,i,hi,rfl⟩:=h
  exact ⟨n+1,2*i+1,by rw [pow_succ];omega,(mesh_right ..).symm⟩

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
def Word.Valid (w:Word) := ∀ s:Box,Reach s → Reach (w.act s)

private theorem composition (u w:Word) (s:Box) : (u.merge w).act s=w.act (u.act s) := by
  unfold Word.act Word.merge
  congr 1 <;> ring

theorem merge_valid {u w z:Word} (hu:u.Valid) (hw:w.Valid) (eq:u.merge w=z) : z.Valid := by
  rintro s hs
  rw [←eq,composition];exact hw _ (hu _ hs)

def unit : Word := ⟨1,0,0,1,0,1⟩
def lbit : Word := ⟨1,0,1,1,0,2⟩
def rbit : Word := ⟨1,1,0,1,1,2⟩
private theorem valid_unit : unit.Valid := by intro s hs;simpa [unit,Word.act] using hs
private theorem valid_lbit : lbit.Valid := by
  intro s hs;simpa [lbit,Word.act,Box.left,Nat.mul_comm] using left_reach hs
private theorem valid_rbit : rbit.Valid := by
  intro s hs;simpa [rbit,Word.act,Box.right,Nat.mul_comm] using right_reach hs

def short : ℕ→ℕ→Word
  | 0,_=>unit
  | n+1,k=>(short n (k/2)).merge (if k%2=0 then lbit else rbit)

private theorem short_valid (n k:ℕ) : (short n k).Valid := by
  induction n generalizing k with
  | zero=>exact valid_unit
  | succ n ih=>
    rw [short]
    split
    · exact merge_valid (ih _) valid_lbit rfl
    · exact merge_valid (ih _) valid_rbit rfl

def evaluate : ℕ→ℕ→ℕ→Word
  | 0,n,k=>short n k
  | depth+1,n,k=>if n≤8 then short n k else
    let e:=n/2
    (evaluate depth (n-e) (k >>> e)).merge (evaluate depth e (k%2^e))

theorem computed {depth n k} {w:Word} (eq:evaluate depth n k=w) : w.Valid := by
  subst w
  induction depth generalizing n k with
  | zero=>exact short_valid n k
  | succ depth ih=>
    rw [evaluate]
    split
    · exact short_valid _ _
    · exact merge_valid (@ih _ _) (@ih _ _) rfl
end MinkowskiSeparation.Jump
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
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def Locked (s:Box) := ∃ k:ℕ,s.m=2^k ∧ s=mesh k s.j ∧ UniqueAt k s.j

def Nested (s t:Box) := s.m ≤ t.m ∧ t.j*s.b<t.m*s.a ∧ t.m*s.c<(t.j+1)*s.d
instance (s t:Box) : Decidable (Nested s t):=by unfold Nested;infer_instance

theorem lock {s t:Box} (source:Locked s) (reach:Reach t) (nest:Nested s t) : Locked t := by
  obtain ⟨k,scale,cell,unique⟩:=source
  obtain ⟨n,j,hj,eq⟩:=reach
  have tm : t.m=2^n:=by rw [eq];rfl
  have tj : t.j=j:=by rw [eq];rfl
  refine ⟨n,tm,by rw [tj];exact eq,?_⟩
  intro i hi live
  obtain ⟨x,hx⟩:=track_of_live hi live
  obtain ⟨small,L,R⟩:=nest
  rw [scale,tm] at small
  have kn : k ≤ n:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp small
  let a:=i/2^(n-k)
  have e : k+(n-k)=n:=by omega
  have raw : Track (mesh (k+(n-k)) i) x ∧ Touch (mesh (k+(n-k)) i):=by rwa [e]
  have ancestor:=track_ancestor raw
  have am : a<2^k:=(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [←pow_add,e])
  have idx : a=s.j:=unique _ am (live_of_track ancestor)
  change Track (mesh k a) x ∧ _ at ancestor
  rw [idx,←cell] at ancestor
  obtain ⟨⟨l,r,_,_⟩,_⟩:=ancestor
  have sb : 0<(s.b:ℝ):=by rw [cell];exact_mod_cast MinkowskiLocalSlopes.Mesh.positive k s.j
  have sd : 0<(s.d:ℝ):=by rw [cell];exact_mod_cast MinkowskiLocalSlopes.Mesh.positive k (s.j+1)
  have LL : (t.j:ℝ)*s.b < (t.m:ℝ)*s.a:=by exact_mod_cast L
  have RR : (t.m:ℝ)*s.c < ((t.j:ℝ)+1)*s.d:=by exact_mod_cast R
  have u : (t.j:ℝ)<(t.m:ℝ)*x:=lt_of_mul_lt_mul_right
    (by nlinarith only [LL,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) t.m)] : (t.j:ℝ)*s.b<((t.m:ℝ)*x)*s.b) sb.le
  have v : (t.m:ℝ)*x<(t.j:ℝ)+1:=lt_of_mul_lt_mul_right
    (by nlinarith only [RR,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) t.m)] : ((t.m:ℝ)*x)*s.d<((t.j:ℝ)+1)*s.d) sd.le
  obtain ⟨⟨_,_,a0,a1⟩,_⟩:=hx
  change (i:ℝ) ≤ (2^n:ℕ)*x at a0
  change ((2^n:ℕ):ℝ)*x ≤ (i:ℝ)+1 at a1
  rw [tm] at u v
  have low : i<t.j+1:=by exact_mod_cast (a0.trans_lt v)
  have high : t.j < i+1:=by exact_mod_cast (u.trans_le a1)
  omega

theorem locked_depth {s:Box} {n:ℕ} (h:Locked s) (scale:s.m=2^n) : s=mesh n s.j ∧ UniqueAt n s.j := by
  obtain ⟨k,m,cell,un⟩:=h
  have eq : k=n:=by
    have a:2^k=2^n:=m.symm.trans scale
    exact (Nat.pow_right_injective (by decide : 2≤2)) a
  subst k;exact ⟨cell,un⟩
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump


def initialCell18 : Box:=⟨0x32d,0x78e,0x452,0xa47,0x1ae76,0x40000⟩
theorem locked18 : Locked initialCell18:=by
  have eq:initialCell18=mesh 18 110198:=by decide +kernel
  refine ⟨18,rfl,?_,?_⟩
  · exact eq
  · intro i hi live
    change i=110198
    obtain ⟨ll,rr⟩:=live.1
    change 27549*262144≤65536*(i+1) at ll
    change 65536*i≤27550*262144 at rr
    rcases (show i=110195 ∨ i=110196 ∨ i=110197 ∨ i=110198 ∨ i=110199 ∨ i=110200 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬Live (mesh 18 110195)) live).elim
    · exact ((by decide +kernel : ¬Live (mesh 18 110196)) live).elim
    · exact ((by decide +kernel : ¬Live (mesh 18 110197)) live).elim
    · rfl
    · exact ((by decide +kernel : ¬Live (mesh 18 110199)) live).elim
    · exact ((by decide +kernel : ¬Live (mesh 18 110200)) live).elim
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump


def initialCell22 : Box:=⟨0x1106,0x287f,0xdd9,0x20f1,0x1ae761,0x400000⟩
private def step22 : Word:=⟨0x1779,0x1106,0x1318,0xdd9,0x1ae761,0x400000⟩
private theorem reach22 : Reach initialCell22 := (show (step22.act root)=initialCell22 by decide +kernel) ▸ (computed (depth:=12) (n:=22) (k:=0x1ae761) (w:=step22) (by decide +kernel)) root root_reach
theorem locked22 : Locked initialCell22:=lock locked18 reach22 (by unfold Nested;decide +kernel)
def initialCell24 : Box:=⟨0x2fe5,0x71ef,0x1edf,0x4970,0x6b9d85,0x1000000⟩
private def step24 : Word:=⟨0x420a,0x2fe5,0x2a91,0x1edf,0x6b9d85,0x1000000⟩
private theorem reach24 : Reach initialCell24 := (show (step24.act root)=initialCell24 by decide +kernel) ▸ (computed (depth:=12) (n:=24) (k:=0x6b9d85) (w:=step24) (by decide +kernel)) root root_reach
theorem locked24 : Locked initialCell24:=lock locked22 reach24 (by unfold Nested;decide +kernel)
def initialCell28 : Box:=⟨0x4ec4,0xbb5f,0x10b2b,0x27b8d,0x6b9d858,0x10000000⟩
private def step28 : Word:=⟨0x6c9b,0x4ec4,0x17062,0x10b2b,0x6b9d858,0x10000000⟩
private theorem reach28 : Reach initialCell28 := (show (step28.act root)=initialCell28 by decide +kernel) ▸ (computed (depth:=12) (n:=28) (k:=0x6b9d858) (w:=step28) (by decide +kernel)) root root_reach
theorem locked28 : Locked initialCell28:=lock locked24 reach28 (by unfold Nested;decide +kernel)
def initialCell30 : Box:=⟨0x159ef,0x336ec,0x2651a,0x5b279,0x1ae76162,0x40000000⟩
private def step30 : Word:=⟨0x1dcfd,0x159ef,0x34d5f,0x2651a,0x1ae76162,0x40000000⟩
private theorem reach30 : Reach initialCell30 := (show (step30.act root)=initialCell30 by decide +kernel) ▸ (computed (depth:=12) (n:=30) (k:=0x1ae76162) (w:=step30) (by decide +kernel)) root root_reach
theorem locked30 : Locked initialCell30:=lock locked28 reach30 (by unfold Nested;decide +kernel)
def initialCell35 : Box:=⟨0x105613,0x26dc80,0x3bf09,0x8e965,0x35cec2c4f,0x800000000⟩
private def step35 : Word:=⟨0x16866d,0x105613,0x52a5c,0x3bf09,0x35cec2c4f,0x800000000⟩
private theorem reach35 : Reach initialCell35 := (show (step35.act root)=initialCell35 by decide +kernel) ▸ (computed (depth:=12) (n:=35) (k:=0x35cec2c4f) (w:=step35) (by decide +kernel)) root root_reach
theorem locked35 : Locked initialCell35:=lock locked30 reach35 (by unfold Nested;decide +kernel)
def initialCell40 : Box:=⟨0x5b918b,0xd9d3c3,0x17d425,0x38af4a,0x6b9d8589f7,0x10000000000⟩
private def step40 : Word:=⟨0x7e4238,0x5b918b,0x20db25,0x17d425,0x6b9d8589f7,0x10000000000⟩
private theorem reach40 : Reach initialCell40 := (show (step40.act root)=initialCell40 by decide +kernel) ▸ (computed (depth:=12) (n:=40) (k:=0x6b9d8589f7) (w:=step40) (by decide +kernel)) root root_reach
theorem locked40 : Locked initialCell40:=lock locked35 reach40 (by unfold Nested;decide +kernel)
def initialCell41 : Box:=⟨0x5b918b,0xd9d3c3,0x7365b0,0x112830d,0xd73b0b13ee,0x20000000000⟩
private def step41 : Word:=⟨0x7e4238,0x5b918b,0x9f1d5d,0x7365b0,0xd73b0b13ee,0x20000000000⟩
private theorem reach41 : Reach initialCell41 := (show (step41.act root)=initialCell41 by decide +kernel) ▸ (computed (depth:=12) (n:=41) (k:=0xd73b0b13ee) (w:=step41) (by decide +kernel)) root root_reach
theorem locked41 : Locked initialCell41:=lock locked40 reach41 (by unfold Nested;decide +kernel)
def initialCell45 : Box:=⟨0x2c8773c,0x69ed833,0xcef73b,0x1ec56d0,0xd73b0b13ee7,0x200000000000⟩
private def step45 : Word:=⟨0x3d660f7,0x2c8773c,0x11d5f95,0xcef73b,0xd73b0b13ee7,0x200000000000⟩
private theorem reach45 : Reach initialCell45 := (show (step45.act root)=initialCell45 by decide +kernel) ▸ (computed (depth:=12) (n:=45) (k:=0xd73b0b13ee7) (w:=step45) (by decide +kernel)) root root_reach
theorem locked45 : Locked initialCell45:=lock locked41 reach45 (by unfold Nested;decide +kernel)
def initialCell49 : Box:=⟨0xd8ec2a1,0x2040653c,0x3976e77,0x88b2f03,0xd73b0b13ee77,0x2000000000000⟩
private def step49 : Word:=⟨0x12b1a29b,0xd8ec2a1,0x4f3c08c,0x3976e77,0xd73b0b13ee77,0x2000000000000⟩
private theorem reach49 : Reach initialCell49 := (show (step49.act root)=initialCell49 by decide +kernel) ▸ (computed (depth:=12) (n:=49) (k:=0xd73b0b13ee77) (w:=step49) (by decide +kernel)) root root_reach
theorem locked49 : Locked initialCell49:=lock locked45 reach49 (by unfold Nested;decide +kernel)
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump


def initialCell54 : Box:=⟨0x2fdb24d1,0x71d78dba,0x70dc7aba,0x10c7aafb3,0x1ae761627dceec,0x40000000000000⟩
private def step54 : Word:=⟨0x41fc68e9,0x2fdb24d1,0x9b9e34f9,0x70dc7aba,0x1ae761627dceec,0x40000000000000⟩
private theorem reach54 : Reach initialCell54 := (show (step54.act root)=initialCell54 by decide +kernel) ▸ (computed (depth:=12) (n:=54) (k:=0x1ae761627dceec) (w:=step54) (by decide +kernel)) root root_reach
theorem locked54 : Locked initialCell54:=lock locked49 reach54 (by unfold Nested;decide +kernel)
def initialCell62 : Box:=⟨0x9b95271af,0x1721b52098,0x212020372,0x4ecce4601,0x1ae761627dceec6f,0x4000000000000000⟩
private def step62 : Word:=⟨0xd6862aee9,0x9b95271af,0x2dacc428f,0x212020372,0x1ae761627dceec6f,0x4000000000000000⟩
private theorem reach62 : Reach initialCell62 := (show (step62.act root)=initialCell62 by decide +kernel) ▸ (computed (depth:=12) (n:=62) (k:=0x1ae761627dceec6f) (w:=step62) (by decide +kernel)) root root_reach
theorem locked62 : Locked initialCell62:=lock locked54 reach62 (by unfold Nested;decide +kernel)
def initialCell70 : Box:=⟨0xb67f4147ba,0x1b221cb978d,0x7d989d0187,0x12ac608dc91,0x1ae761627dceec6f79,0x400000000000000000⟩
private def step70 : Word:=⟨0xfba28a4fd3,0xb67f4147ba,0xad2d6bdb0a,0x7d989d0187,0x1ae761627dceec6f79,0x400000000000000000⟩
private theorem reach70 : Reach initialCell70 := (show (step70.act root)=initialCell70 by decide +kernel) ▸ (computed (depth:=12) (n:=70) (k:=0x1ae761627dceec6f79) (w:=step70) (by decide +kernel)) root root_reach
theorem locked70 : Locked initialCell70:=lock locked62 reach70 (by unfold Nested;decide +kernel)
def initialCell80 : Box:=⟨0x2721e4618598,0x5d16ff534e1b,0x43b3a3eb333b,0xa10d4274a8bd,0x6b9d8589f73bb1bde592,0x100000000000000000000⟩
private def step80 : Word:=⟨0x35f51af1c883,0x2721e4618598,0x5d599e897582,0x43b3a3eb333b,0x6b9d8589f73bb1bde592,0x100000000000000000000⟩
private theorem reach80 : Reach initialCell80 := (show (step80.act root)=initialCell80 by decide +kernel) ▸ (computed (depth:=12) (n:=80) (k:=0x6b9d8589f73bb1bde592) (w:=step80) (by decide +kernel)) root root_reach
theorem locked80 : Locked initialCell80:=lock locked70 reach80 (by unfold Nested;decide +kernel)
def initialCell92 : Box:=⟨0x20a68297ec23b1,0x4dab965c9a10a9,0x140f7b043ca549,0x2fb881203bbc30,0x6b9d8589f73bb1bde592835,0x100000000000000000000000⟩
private def step92 : Word:=⟨0x2d0513c4adecf8,0x20a68297ec23b1,0x1ba9061bff16e7,0x140f7b043ca549,0x6b9d8589f73bb1bde592835,0x100000000000000000000000⟩
private theorem reach92 : Reach initialCell92 := (show (step92.act root)=initialCell92 by decide +kernel) ▸ (computed (depth:=12) (n:=92) (k:=0x6b9d8589f73bb1bde592835) (w:=step92) (by decide +kernel)) root root_reach
theorem locked92 : Locked initialCell92:=lock locked80 reach92 (by unfold Nested;decide +kernel)
def initialCell107 : Box:=⟨0x5c2db87260b0feda,0xdb47489aa7f882d7,0x33bda442a1028e1b,0x7b154eec6fcf50ee,0x35cec2c4fb9dd8def2c941ad25d,0x800000000000000000000000000⟩
private def step107 : Word:=⟨0x7f199028474783fd,0x5c2db87260b0feda,0x4757aaa9ceccc2d3,0x33bda442a1028e1b,0x35cec2c4fb9dd8def2c941ad25d,0x800000000000000000000000000⟩
private theorem reach107 : Reach initialCell107 := (show (step107.act root)=initialCell107 by decide +kernel) ▸ (computed (depth:=12) (n:=107) (k:=0x35cec2c4fb9dd8def2c941ad25d) (w:=step107) (by decide +kernel)) root root_reach
theorem locked107 : Locked initialCell107:=lock locked92 reach107 (by unfold Nested;decide +kernel)
def initialCell126 : Box:=⟨0x146d069a46c5844dfb6,0x309708af5d35ef52de5,0x374d2601099ecbd0a57,0x838da3ece8d49a6950b,0x1ae761627dceec6f7964a0d692ecfa64,0x40000000000000000000000000000000⟩
private def step126 : Word:=⟨0x1c2a021516706b04e2f,0x146d069a46c5844dfb6,0x4c407debdf35ce98ab4,0x374d2601099ecbd0a57,0x1ae761627dceec6f7964a0d692ecfa64,0x40000000000000000000000000000000⟩
private theorem reach126 : Reach initialCell126 := (show (step126.act root)=initialCell126 by decide +kernel) ▸ (computed (depth:=12) (n:=126) (k:=0x1ae761627dceec6f7964a0d692ecfa64) (w:=step126) (by decide +kernel)) root root_reach
theorem locked126 : Locked initialCell126:=lock locked107 reach126 (by unfold Nested;decide +kernel)
def initialCell148 : Box:=⟨0x36ca3a4a8dbf9caf0a46b2,0x8256334a57571fb0802235,0x454230b8cea343d6c89a53,0xa4c1590257075afd6a516f,0x6b9d8589f73bb1bde592835a4bb3e991b86ee,0x10000000000000000000000000000000000000⟩
private def step148 : Word:=⟨0x4b8bf8ffc997830175db83,0x36ca3a4a8dbf9caf0a46b2,0x5f7f284988641726a1b71c,0x454230b8cea343d6c89a53,0x6b9d8589f73bb1bde592835a4bb3e991b86ee,0x10000000000000000000000000000000000000⟩
private theorem reach148 : Reach initialCell148 := (show (step148.act root)=initialCell148 by decide +kernel) ▸ (computed (depth:=12) (n:=148) (k:=0x6b9d8589f73bb1bde592835a4bb3e991b86ee) (w:=step148) (by decide +kernel)) root root_reach
theorem locked148 : Locked initialCell148:=lock locked126 reach148 (by unfold Nested;decide +kernel)
def initialCell174 : Box:=⟨0x209f7007f57ef7b939b893353d,0x4d9ac35138169039a1d5a393fc,0x33126e77610599ada57e30c4f2,0x797e06b432d8038e08e84a4e83,0x1ae761627dceec6f7964a0d692ecfa646e1bbacdbe3a,0x40000000000000000000000000000000000000000000⟩
private def step174 : Word:=⟨0x2cfb534942979880681d105ebf,0x209f7007f57ef7b939b893353d,0x466b983cd1d269e0636a198991,0x33126e77610599ada57e30c4f2,0x1ae761627dceec6f7964a0d692ecfa646e1bbacdbe3a,0x40000000000000000000000000000000000000000000⟩
private theorem reach174 : Reach initialCell174 := (show (step174.act root)=initialCell174 by decide +kernel) ▸ (computed (depth:=12) (n:=174) (k:=0x1ae761627dceec6f7964a0d692ecfa646e1bbacdbe3a) (w:=step174) (by decide +kernel)) root root_reach
theorem locked174 : Locked initialCell174:=lock locked148 reach174 (by unfold Nested;decide +kernel)
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Jump

private def octet (k:ℕ):Word:=
  let at_:=6*k
  ⟨(0x410810c20c11031421431011441c32051c21c52031c41411852442c72832c83453072422473053482c32872c42451811c62c53893443cb48744a34338b4c854d48544c4c74092c22c94074cc44548d5484cb38334a44748b3c43493852c61c120734644b4054ce5c958d4444cf68b7526476116ca5cd40344e64b7936c875588d7d25c559174c7d36875d064950b34234b5096505c76937cc7515855d27cd8957486d378b64e44340d5ca6d160765274b68f4c444d5895ce4c540b446347201 >>> at_) % 64,(0x20734644b4054ce5c958d4444cf68b7526476116ca5cd40344e64b7936c875588d7d25c559174c7d36875d064950b34234b5096505c76937cc7515855d27cd8957486d378b64e44340d5ca6d160765274b68f4c444d5895ce4c540b4463472011c62c53893443cb48744a34338b4c854d48544c4c74092c22c94074cc44548d5484cb38334a44748b3c43493852c61c11852442c72832c83453072422473053482c32872c42451811441c32051c21c52031c41411031421431010c20c1081040 >>> at_) % 64,(0x10420430830440c50850c40451070c81470871480c710504614910b1ca0cb20d14c1c90891cc14d20b0ca1cb10914604718b14e24d10f2d21d128d0ce2d32153521513131d024b08b2501d33111523552132ce0cd2911d22cf10d24e14b1870481cd1912d01533972563511133da2dd4991d845b2973500d13992de4db21d56235f49715645d31f4da1d74192542cd08d2d42594171da4df31d45615749f36255d21b4de2d93910d035729b4581d949d2da3d31113562573931502d118d1c8 >>> at_) % 64,(0x481cd1912d01533972563511133da2dd4991d845b2973500d13992de4db21d56235f49715645d31f4da1d74192542cd08d2d42594171da4df31d45615749f36255d21b4de2d93910d035729b4581d949d2da3d31113562573931502d118d1c804718b14e24d10f2d21d128d0ce2d32153521513131d024b08b2501d33111523552132ce0cd2911d22cf10d24e14b18704614910b1ca0cb20d14c1c90891cc14d20b0ca1cb1091460451070c81470871480c71050440c50850c4043083042041 >>> at_) % 64,k,256⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem octet_table:∀ k:Fin 256,octet k.val=short 8 k.val:=by decide +kernel

private theorem valid_octet (k:ℕ) (small:k<256):(octet k).Valid:=by
  rw [octet_table ⟨k,small⟩]
  exact computed (depth:=0) (n:=8) (k:=k) rfl

def evaluateOctets : ℕ→ℕ→ℕ→Word
  | 0,n,k=>evaluate 0 n k
  | depth+1,n,k=>if n=8 ∧ k<256 then octet k else if n≤8 then short n k else
    let e:=n/2
    (evaluateOctets depth (n-e) (k >>> e)).merge (evaluateOctets depth e (k%2^e))

theorem computed_octets {depth n k} {w:Word} (eq:evaluateOctets depth n k=w):w.Valid:=by
  subst w
  induction depth generalizing n k with
  | zero=>exact computed (depth:=0) rfl
  | succ depth ih=>
    rw [evaluateOctets]
    split
    · rename_i cond;exact valid_octet k cond.2
    split
    · exact computed (depth:=0) (n:=n) (k:=k) rfl
    · exact merge_valid (@ih _ _) (@ih _ _) rfl

end MinkowskiSeparation.Jump

namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
def finalAddress (s:Box) (n:ℕ):ℕ:=2^n*s.a/s.b
def containsAddress (s:Box) (n:ℕ):Bool:=
  let j:=finalAddress s n
  decide (j<2^n ∧ s.m≤2^n ∧ j*s.b<2^n*s.a ∧ 2^n*s.c<(j+1)*s.d)

end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def alignedOctets:ℕ→ℕ→ℕ→Word
  | 0,n,k=>short n k
  | depth+1,n,k=>if n≤8 then evaluateOctets 1 n k else
    let e:=8*max 1 (n/16)
    (alignedOctets depth (n-e) (k >>> e)).merge (alignedOctets depth e (k%2^e))

theorem aligned_valid (depth n k:ℕ):(alignedOctets depth n k).Valid:=by
  induction depth generalizing n k with
  | zero=>exact computed (depth:=0) (n:=n) (k:=k) rfl
  | succ d ih=>
    simp only [alignedOctets]
    split
    · exact computed_octets (depth:=1) (n:=n) (k:=k) rfl
    · exact merge_valid (ih _ _) (ih _ _) rfl

def alignedJump (s:Box) (h:ℕ):Box:=
  let m:=2^h
  let k:=(s.m*m*s.a/s.b)%m
  (alignedOctets 30 h k).act s

def alignedJumps:List ℕ→Box→Option Box
  | [],s=>some s
  | h::tail,s=>
    let t:=alignedJump s h
    if Nested s t then alignedJumps tail t else none

theorem aligned_jumps_lock (hs:List ℕ) {s t:Box} (ls:Locked s) (rs:Reach s)
    (ok:alignedJumps hs s=some t):Locked t ∧ Reach t:=by
  induction hs generalizing s with
  | nil=>cases ok;exact ⟨ls,rs⟩
  | cons h tail ih=>
    simp only [alignedJumps] at ok
    split at ok
    · rename_i yes
      have rt:Reach (alignedJump s h):=aligned_valid _ _ _ s rs
      exact ih (lock ls rt yes) rt ok
    · contradiction

def alignedPrefix (ds:List ℕ) (n:ℕ):Bool:=
  match alignedJumps ds initialCell174 with
  | some s=>containsAddress s n
  | none=>false

theorem verified_aligned_prefix {ds:List ℕ} {n:ℕ} (ok:alignedPrefix ds n=true):∃j:ℕ,Locked (mesh n j) ∧ j<2^n:=by
  unfold alignedPrefix at ok
  split at ok
  · rename_i s eq
    have reach:Reach initialCell174:=⟨174,initialCell174.j,by decide +kernel,(locked_depth locked174 (n:=174) (by decide +kernel)).1⟩
    have ls:=(aligned_jumps_lock ds locked174 reach eq).1
    obtain ⟨fit,within,l,r⟩:=of_decide_eq_true ok
    let j:=finalAddress s n
    exact ⟨j,lock ls ⟨n,j,fit,rfl⟩ ⟨within,l,r⟩,fit⟩
  · contradiction

end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Jump

def radix:ℕ:=2^129
def Word.pack (w:Word):ℕ:=(w.a+radix*w.b)+radix^2*(w.c+radix*w.d)
def unpack (k m v:ℕ):Word:=
  let lo:=v%radix^2
  let hi:=v >>> 258
  ⟨lo%radix,lo >>> 129,hi%radix,hi >>> 129,k,m⟩

def packedProduct (l r:ℕ):ℕ:=
  let a:=l%radix^2
  let b:=l >>> 258
  let lo:=r%radix^2
  let hi:=r >>> 258
  a*(lo%radix+((hi%radix) <<< 258))+
    b*((lo >>> 129)+((hi >>> 129) <<< 258))

def RowBound (w:Word):Prop:=w.a+w.b≤w.m ∧ w.c+w.d≤w.m

instance (w:Word):Decidable (RowBound w):=by unfold RowBound;infer_instance

theorem merge_row_bound {l r:Word} (L:RowBound l) (R:RowBound r):RowBound (l.merge r):=by
  obtain ⟨L1,L2⟩:=L
  obtain ⟨R1,R2⟩:=R
  unfold RowBound Word.merge
  constructor
  · nlinarith only [Nat.mul_le_mul_right r.a L1,Nat.mul_le_mul_right r.b L2,Nat.mul_le_mul_left l.m R1]
  · nlinarith only [Nat.mul_le_mul_right r.c L1,Nat.mul_le_mul_right r.d L2,Nat.mul_le_mul_left l.m R2]

theorem separate {q a b:ℕ} (less:a<q):
    (a+q*b)%q=a ∧ (a+q*b)/q=b:=by
  have qp:0<q:=by omega
  simp [Nat.mod_eq_of_lt less,Nat.add_mul_div_left _ _ qp,Nat.div_eq_of_lt less]

theorem packed_fields (w:Word) (bounds:RowBound w) (small:w.m<radix):
    w.pack%radix^2=w.a+radix*w.b ∧
    w.pack >>> 258=w.c+radix*w.d ∧
    (w.a+radix*w.b)%radix=w.a ∧ (w.a+radix*w.b) >>> 129=w.b ∧
    (w.c+radix*w.d)%radix=w.c ∧ (w.c+radix*w.d) >>> 129=w.d:=by
  obtain ⟨L,R⟩:=bounds
  have A:w.a<radix:=by omega
  have B:w.b<radix:=by omega
  have C:w.c<radix:=by omega
  have lo:w.a+radix*w.b<radix^2:=by nlinarith only [A,Nat.mul_le_mul_left radix (show w.b+1≤radix by omega)]
  have pair:=separate (b:=w.c+radix*w.d) lo
  have one:=separate (b:=w.b) A
  have two:=separate (b:=w.d) C
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  change w.pack%radix^2=_ ∧ w.pack/(2^258)=_ ∧ _%radix=_ ∧ _/radix=_ ∧ _%radix=_ ∧ _/radix=_
  rw [show (2:ℕ)^258=radix^2 by decide +kernel]
  exact ⟨pair.1,pair.2,one.1,one.2,two.1,two.2⟩

theorem packed_merge (l r:Word) (L:RowBound l) (R:RowBound r) (lm:l.m<radix) (rm:r.m<radix):
    packedProduct l.pack r.pack=(l.merge r).pack:=by
  obtain ⟨l0,l1,_,_,_,_⟩:=packed_fields l L lm
  obtain ⟨r0,r1,a,b,c,d⟩:=packed_fields r R rm
  dsimp only [packedProduct]
  rw [l0,l1,r0,r1,a,b,c,d,Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (2:ℕ)^258=radix^2 by decide +kernel]
  unfold Word.pack Word.merge
  ring

theorem unpack_pack (w:Word) (h:RowBound w) (small:w.m<radix):
    unpack w.j w.m w.pack=w:=by
  obtain ⟨l,r,a,b,c,d⟩:=packed_fields w h small
  dsimp only [unpack]
  rw [l,r,a,b,c,d]

def Good (n k:ℕ) (w:Word):Prop:=w.Valid ∧ w.m=2^n ∧ w.j=k ∧ RowBound w

theorem good_merge {m n i j:ℕ} {l r:Word} (L:Good m i l) (R:Good n j r):
    Good (m+n) (i*2^n+j) (l.merge r):=by
  obtain ⟨lv,lm,li,lb⟩:=L
  obtain ⟨rv,rm,ri,rb⟩:=R
  exact ⟨merge_valid lv rv rfl,by change l.m*r.m=_;rw [lm,rm,pow_add],
    by change l.j*r.m+r.j=_;rw [li,rm,ri],merge_row_bound lb rb⟩

theorem short_good {n k:ℕ} (lt:k<2^n):Good n k (short n k):=by
  induction n generalizing k with
  | zero=>
    have eq:k=0:=by simpa using (Nat.eq_zero_of_le_zero (by simpa using lt))
    subst k
    exact ⟨computed (depth:=0) (n:=0) (k:=0) rfl,rfl,rfl,by decide +kernel⟩
  | succ n ih=>
    have bound:k/2<2^n:=by rw [pow_succ] at lt;omega
    have prev:=ih bound
    rw [short]
    split
    · rename_i even
      have bit:Good 1 0 lbit:=⟨computed (depth:=0) (n:=1) (k:=0) (by decide +kernel),rfl,rfl,by decide +kernel⟩
      simpa [show k/2*2+k%2=k by omega,show k/2*2=k by omega] using good_merge prev bit
    · rename_i odd
      have bit:Good 1 1 rbit:=⟨computed (depth:=0) (n:=1) (k:=1) (by decide +kernel),rfl,rfl,by decide +kernel⟩
      simpa [show k/2*2+1=k by omega] using good_merge prev bit

end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.Jump
def pack8 (k:ℕ):ℕ:=(((0x402011c13421814432c24031414c43835c52425853434441014c53c46872c37484856471c26074456c82835c73444050c14463856492c478b4c76ca20374b54888d3457cc4875c914258944774c3057cd4c868b1c35ca40764b2445092c53460813472c650b24564e4095cd1c468f4cb7d230775144a58d1435ce48b7d334889554d7522056d14cc7932c765038944b0c240b3495d02876d344c6111c565248d7552c86933cb4ce10344d34a5912475d238b4cf14440d2c944e18534b1c62070411c81872cd14639124b3501053d32ce4971c945628d3510c43932cf4da20b55d3524991474583114db1ca41724d2d00832d124e4191cb4de31345b14849d35556220d4df2d23970c535629145d1cc49f2d33da1073572503991492d418b1cd04218d14b2541092d91d02970c72da21335f14c31d1d12560852571d231f14d3622152dd0c829b1d32de10b25914e19104315010d1d70ca21b1511d80871d915221d0cb1da10f1530441110cd1560891570ce1130450d008b0d104608d047048001 >>> (12*k))%16777216)*0x200000000000000000000000000000040000000000000000000000000000008000000000000000000000000000001) &&& 0x1f8000000000000000000000000000000fc0000000000000000000000000000007e0000000000000000000000000000003f

set_option maxRecDepth 10000 in
private theorem lookup8:∀k:Fin 256,pack8 k.val=(short 8 k.val).pack:=by decide +kernel

def Encoded (n k v:ℕ):Prop:=∃w:Word,Good n k w ∧ w.pack=v

theorem encoded8 {k:ℕ} (h:k<2^8):Encoded 8 k (pack8 k):=
  ⟨short 8 k,short_good h,(lookup8 ⟨k,h⟩).symm⟩

theorem packed_double {n k:ℕ} {F:ℕ→ℕ} (size:2^n<radix)
    (sound:∀{i:ℕ},i<2^n → Encoded n i (F i)) (small:k<2^(n+n)):
    Encoded (n+n) k (packedProduct (F (k >>> n)) (F (k%2^n))):=by
  have powPos:0<2^n:=by positivity
  have left:k>>>n<2^n:=by rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul powPos,←pow_add];exact small
  obtain ⟨l,L,lp⟩:=sound left
  obtain ⟨r,R,rp⟩:=sound (Nat.mod_lt _ powPos)
  have id:(k >>> n)*2^n+k%2^n=k:=by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_add_mod' ..
  have h:=good_merge L R
  rw [id] at h
  refine ⟨l.merge r,h,?_⟩
  rw [←lp,←rp];symm
  exact packed_merge l r L.2.2.2 R.2.2.2 (L.2.1 ▸ size) (R.2.1 ▸ size)
def pack16 (k:ℕ):ℕ:=packedProduct (pack8 (k >>> 8)) (pack8 (k%256))
theorem encoded16 {k:ℕ} (small:k<2^16):Encoded 16 k (pack16 k):=
  packed_double (n:=8) (by decide +kernel) encoded8 small
def pack32 (k:ℕ):ℕ:=packedProduct (pack16 (k >>> 16)) (pack16 (k%65536))
theorem encoded32 {k:ℕ} (small:k<2^32):Encoded 32 k (pack32 k):=
  packed_double (n:=16) (by decide +kernel) encoded16 small
def pack64 (k:ℕ):ℕ:=packedProduct (pack32 (k >>> 32)) (pack32 (k%4294967296))
theorem encoded64 {k:ℕ} (small:k<2^64):Encoded 64 k (pack64 k):=
  packed_double (n:=32) (by decide +kernel) encoded32 small
def pack128 (k:ℕ):ℕ:=packedProduct (pack64 (k >>> 64)) (pack64 (k%18446744073709551616))
theorem encoded128 {k:ℕ} (small:k<2^128):Encoded 128 k (pack128 k):=
  packed_double (n:=64) (by decide +kernel) encoded64 small

def word128 (k:ℕ):Word:=unpack k (2^128) (pack128 k)
theorem word128_valid {k:ℕ} (small:k<2^128):(word128 k).Valid:=by
  obtain ⟨w,⟨v,m,j,r⟩,eq⟩:=encoded128 small
  unfold word128
  rw [←eq,←m,←j,unpack_pack w r (m ▸ (by decide +kernel : 2^128<radix))]
  exact v
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def blockWords:ℕ→ℕ→ℕ→Word
  | 0,n,k=>short n k
  | depth+1,n,k=>if n=128 ∧ k<2^128 then word128 k else if n≤128 then alignedOctets 10 n k else
    let e:=128*max 1 (n/256)
    (blockWords depth (n-e) (k >>> e)).merge (blockWords depth e (k%2^e))

theorem block_valid (depth n k:ℕ):(blockWords depth n k).Valid:=by
  induction depth generalizing n k with
  | zero=>exact computed (depth:=0) (n:=n) (k:=k) rfl
  | succ d ih=>
    simp only [blockWords]
    split
    · rename_i yes; exact word128_valid yes.2
    split
    · exact aligned_valid 10 n k
    · exact merge_valid (ih _ _) (ih _ _) rfl

def blockJump (s:Box) (h:ℕ):Box:=
  let m:=2^h
  let k:=(s.m*m*s.a/s.b)%m
  (blockWords 30 h k).act s

def blockJumps:List ℕ→Box→Option Box
  | [],s=>some s
  | h::tail,s=>
    let t:=blockJump s h
    if Nested s t then blockJumps tail t else none

theorem block_jumps_lock (hs:List ℕ) {s t:Box} (ls:Locked s) (rs:Reach s)
    (ok:blockJumps hs s=some t):Locked t ∧ Reach t:=by
  induction hs generalizing s with
  | nil=>cases ok;exact ⟨ls,rs⟩
  | cons h tail ih=>
    simp only [blockJumps] at ok
    split at ok
    · rename_i yes
      have rt:Reach (blockJump s h):=block_valid _ _ _ s rs
      exact ih (lock ls rt yes) rt ok
    · contradiction

def blockPrefix (ds:List ℕ) (n:ℕ):Bool:=
  match blockJumps ds initialCell174 with
  | some s=>containsAddress s n
  | none=>false

theorem verified_block_prefix {ds:List ℕ} {n:ℕ} (ok:blockPrefix ds n=true):∃j:ℕ,Locked (mesh n j) ∧ j<2^n:=by
  unfold blockPrefix at ok
  split at ok
  · rename_i s eq
    have reach:Reach initialCell174:=⟨174,initialCell174.j,by decide +kernel,(locked_depth locked174 (n:=174) (by decide +kernel)).1⟩
    have ls:=(block_jumps_lock ds locked174 reach eq).1
    obtain ⟨fit,within,l,r⟩:=of_decide_eq_true ok
    let j:=finalAddress s n
    exact ⟨j,lock ls ⟨n,j,fit,rfl⟩ ⟨within,l,r⟩,fit⟩
  · contradiction

end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Witnesses
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
private noncomputable def pre (s : ℝ) := (5-2*s)/(12-5*s)
private theorem precell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hit : f s=(4+s)/(12-5*s)) :
    pre s∈Ioo (0:ℝ) (1/2) ∧ f (pre s)=pre s ∧ 27549≤65536*pre s ∧ 65536*pre s≤27550 := by
  have den : 0<12-5*s:=by linarith [hs.2]
  have mem : pre s∈Ioo (0:ℝ) (1/2):=⟨div_pos (by linarith [hs.2]) den,(div_lt_iff₀ den).mpr (by linarith [hs.2])⟩
  have val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hs.1.le,hs.2.le⟩
  change f (pre s)=(13+f s)/32 at val_
  have fixed : f (pre s)=pre s:=by
    rw [val_,hit,pre]
    apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) den.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ den.ne'];ring
  have rows : (CapturedTuple.live 20).all (fun v=>decide (925*512≤v.2.2.2.2 ∧ v.2.2.2.2+1≤926*512))=true:=by decide +kernel
  obtain ⟨v,membership,lo,hi⟩:=CapturedTuple.cover hf ⟨hs.1.le,hs.2.le⟩ hit 20
  obtain ⟨left,right⟩:=of_decide_eq_true (List.all_eq_true.mp rows v membership)
  have l : (925:ℝ)*512≤v.2.2.2.2:=by exact_mod_cast left
  have r : (v.2.2.2.2:ℝ)+1≤926*512:=by exact_mod_cast right
  rw [fixed] at val_
  norm_num at lo hi
  exact ⟨mem,fixed,by linarith only [l,lo,val_],by linarith only [r,hi,val_]⟩

end MinkowskiSeparation.Witnesses

namespace MinkowskiSeparation.CenterGrowth
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1
theorem fixed_live {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (hz:Located 16 27549 z)
    (fixed:f z=z) (n:ℕ) : ∃ i:ℕ,i<2^n ∧ Located n i z ∧ Live (mesh n i):=by
  have win:=hz
  norm_num [Located] at win
  have domain:z∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨i,hi,l,r,L,R⟩:=locate hf domain n
  rw [fixed] at L R
  refine ⟨i,hi,⟨L,R⟩,live_of_track (x:=z) ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
  · exact (div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp l
  · exact (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp r
  · exact_mod_cast L
  · exact_mod_cast R
  · change 27549*2^n ≤ 65536*(i+1)
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.1 (by positivity : 0 ≤ (2:ℝ)^n),R] :
      (27549:ℝ)*2^n≤65536*((i:ℝ)+1))
  · change 65536*i ≤ 27550*2^n
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.2 (by positivity : 0 ≤ (2:ℝ)^n),L] :
      (65536:ℝ)*i≤27550*2^n)


theorem common_of_locked {n:ℕ} (proof:∃ j:ℕ,Locked (mesh n j) ∧ j<2^n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃j:ℕ,∀x∈Ioo (0:ℝ) (1/2),f x=x → Located n j x:=by
  obtain ⟨j,held,_⟩:=proof
  have unique:UniqueAt n j:=(locked_depth held (n:=n) rfl).2
  refine ⟨j,?_⟩
  intro x hx fx
  obtain ⟨s,hs,eq,hit⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf x hx fx) fx
  obtain ⟨_,_,l,r⟩:=MinkowskiSeparation.Witnesses.precell hf hs hit
  change x=MinkowskiSeparation.Witnesses.pre s at eq
  rw [←eq] at l r
  have loc:Located 16 27549 x:=by norm_num [Located];exact ⟨l,r⟩
  obtain ⟨i,hi,mem,live⟩:=fixed_live hf loc fx n
  exact (unique i hi live) ▸ mem
end MinkowskiSeparation.CenterGrowth

namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
private theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
  induction k with
  | zero=>have h : j=0 := by omega
          simp [h]
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le jk with rfl|lt
    · rfl
    · have pos : 0<(1:ℝ)/((vertex n k).2*(vertex n (k+1)).2:ℝ) := by
        have a : (0:ℝ)<(vertex n k).2 := by exact_mod_cast positive n k
        have b : (0:ℝ)<(vertex n (k+1)).2 := by exact_mod_cast positive n (k+1)
        exact div_pos zero_lt_one (mul_pos a b)
      have w:=width n k (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)

theorem increasing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro a ha b hb le
  rcases le.eq_or_lt with rfl|lt
  · rfl
  by_contra! down
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2/(f a-f b)) (show (1:ℝ)<2 by norm_num)
  have gap:= (div_lt_iff₀ (sub_pos.mpr down)).mp hn
  obtain ⟨j,jb,aj,_,_,high⟩:=locate hf ha n
  obtain ⟨k,_,_,bk,low,_⟩:=locate hf hb n
  have ranks : (k:ℝ)+1<j := by linarith
  have ord : k+1≤j := by exact_mod_cast ranks.le
  exact (not_le.mpr lt) (bk.trans ((ordered n ord jb.le).trans aj))

private theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using jb
          subst j;decide
  | succ n ih=>
    have under : j/2<2^n := by rw [pow_succ] at jb;omega
    have prev:=ih (j/2) under
    have pl:=positive n (j/2)
    have pr:=positive n (j/2+1)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega

private theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
  have a:=positive n j
  have b:=positive n (j+1)
  have s:=den_sum n j jb
  have h : n+1≤(vertex n j).2*(vertex n (j+1)).2 := by
    have p:=Nat.zero_le (((vertex n j).2-1)*((vertex n (j+1)).2-1))
    have eq1 : (vertex n j).2=(vertex n j).2-1+1 := by omega
    have eq2 : (vertex n (j+1)).2=(vertex n (j+1)).2-1+1 := by omega
    calc
      n+1 ≤ ((vertex n j).2-1)+((vertex n (j+1)).2-1)+1 := by omega
      _ ≤ ((vertex n j).2-1+1)*((vertex n (j+1)).2-1+1) := by nlinarith only [p]
      _ = _ := congrArg₂ Nat.mul eq1.symm eq2.symm
  rw [width n j jb]
  gcongr
  exact_mod_cast h

private theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq : 2^(t+1)*k=2*(2^t*k) := by ring
    change point (m+t+1) (2^(t+1)*k)=_
    rw [eq]
    simpa only [point,even_vertex] using ih

theorem dyadic_fiber {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (m k : ℕ) (val : f x=(k:ℝ)/2^m) : x=point m k := by
  have all (s : ℕ) : |x-point m k|≤1/((m+s:ℕ)+1:ℝ) := by
    obtain ⟨j,jb,low,hi,yl,yr⟩:=locate hf hx (m+s)
    have scale : (2:ℝ)^(m+s)*f x=(2^s*k:ℕ) := by rw [val,pow_add];push_cast;field_simp
    rw [scale] at yl yr
    have p : j≤2^s*k := by exact_mod_cast yl
    have q : 2^s*k≤j+1 := by exact_mod_cast yr
    have w:=narrow (m+s) j jb
    rw [←inherited m k s]
    rcases (show 2^s*k=j ∨ 2^s*k=j+1 by omega) with eq|eq
    · rw [eq,abs_of_nonneg (sub_nonneg.mpr low)];linarith
    · rw [eq,abs_of_nonpos (sub_nonpos.mpr hi)];linarith
  by_contra ne
  have pos : 0 < |x-point m k| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨s,lt⟩:=exists_nat_gt (1 / |x-point m k|)
  have sep:=(div_lt_iff₀ pos).mp lt
  have den : 0<((m+s:ℕ):ℝ)+1 := by positivity
  have small:=(le_div_iff₀ den).mp (all s)
  push_cast at small
  nlinarith only [small,sep,mul_nonneg (Nat.cast_nonneg m) pos.le,pos]

def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega

noncomputable def dyad (v : ℕ×ℕ) : ℝ := (v.1:ℝ)/2^v.2

theorem question_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (p q : ℕ) (qp : 0<q) (le : p≤q) :
    f ((p:ℝ)/q)=dyad (question p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · rename_i z;subst p
      simp [dyad,hf.2.1]
    split
    · rename_i l
      have e : p=q := by omega
      subst p
      simp [dyad,Nat.ne_of_gt qp,hf.2.2.1]
    rename_i pq
    have ppos : 0<p := by omega
    have pR : (0:ℝ)<p := by exact_mod_cast ppos
    have qR : (0:ℝ)<q := by exact_mod_cast qp
    split
    · rename_i lower
      have less : q-p<q := by omega
      have pos : 0<q-p := by omega
      have cast : ((q-p:ℕ):ℝ)=(q:ℝ)-p := Nat.cast_sub le
      have pqr : (0:ℝ)<q-p := sub_pos.mpr (by exact_mod_cast (show p<q by omega))
      let v:=(p:ℝ)/(q-p:ℕ)
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast (show p≤q-p by omega))⟩
      have domain : v/(1+v)=(p:ℝ)/q := by
        dsimp [v];rw [cast];field_simp [pqr.ne'];ring
      have left:=hf.2.2.2.2 v in_
      rw [domain] at left
      have u:=ih (q-p) less p pos (by omega)
      change f v=_ at u
      rw [left,u]
      dsimp [dyad]
      rw [pow_succ,div_div]
    · have other : 2*p-q≤p := by omega
      have fit : q≤2*p := by omega
      let v:=((2*p-q:ℕ):ℝ)/p
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one pR).mpr (by exact_mod_cast other)⟩
      have domain : 1/(2-v)=(p:ℝ)/q := by
        dsimp [v];rw [Nat.cast_sub fit,Nat.cast_mul,Nat.cast_ofNat]
        field_simp [pR.ne',qR.ne'] <;> ring <;> simp [qR.ne']
      have right:=(OMA.R_oeis_a048820_R1.right_branch hf in_).2
      rw [domain] at right
      have u:=ih p (by omega) _ ppos other
      change f v=_ at u
      rw [right,u]
      dsimp [dyad];push_cast
      rw [pow_succ]
      field_simp


end MinkowskiLocalSlopes.Mesh.Orbit

namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
theorem mesh_value {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (hi : i≤2^n) :
    point n i∈Icc (0:ℝ) 1 ∧ f (point n i)=(i:ℝ)/2^n := by
  have bound : (i:ℝ)≤2^n:=by exact_mod_cast hi
  have ordinate : (i:ℝ)/2^n∈Icc (f 0) (f 1):=by
    rw [hf.2.1,hf.2.2.1]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr bound⟩
  obtain ⟨z,hz,h⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hf.1 ordinate
  have e:=Orbit.dyadic_fiber hf hz n i h
  rw [e] at hz h
  exact ⟨hz,h⟩

structure Interior (s : Box) (p q : ℕ) : Prop where
  bp : 0<s.b
  dp : 0<s.d
  mp : 0<s.m
  qp : 0<q
  first : s.a*q<s.b*p
  last : p*s.d<s.c*q
  determinant : s.b*s.c=s.a*s.d+1

theorem Interior.den {s p q} (h : Interior s p q) : s.b+s.d≤q := by
  have lo:=h.first
  have hi:=h.last
  let u:=s.b*p-s.a*q
  let v:=s.c*q-p*s.d
  have eu : s.a*q+u=s.b*p:=by dsimp [u];omega
  have ev : p*s.d+v=s.c*q:=by dsimp [v];omega
  have up : 1≤u:=by dsimp [u];omega
  have vp : 1≤v:=by dsimp [v];omega
  have sum : s.b*v+s.d*u=q:=by
    nlinarith only [congrArg (·*q) h.determinant,congrArg (s.d*·) eu,congrArg (s.b*·) ev]
  have h1:=Nat.mul_le_mul_left s.b vp
  have h2:=Nat.mul_le_mul_left s.d up
  simpa only [Nat.mul_one] using (show s.b*1+s.d*1≤q by omega)

def Except (x : ℝ) : Prop :=
  x=1/2 ∨ x=3/7 ∨ x=8/19 ∨ x=4/7 ∨ x=11/19

def Good (Q : ℕ) (s : Box) : Prop :=
  ∀ {n i : ℕ}, i<2^n → s=mesh n i → ∀ {f : ℝ→ℝ}, IsMinkowskiQuestionMark f →
    ∀ p q : ℕ, q≤Q → Interior s p q →
      Except ((p:ℝ)/q) ∨ 1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q|

theorem range_bound {n i p q : ℕ} (hi : i<2^n) (h : Interior (mesh n i) p q)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    ((i:ℝ)/2^n)≤f ((p:ℝ)/q) ∧ f ((p:ℝ)/q)≤((i:ℝ)+1)/2^n := by
  obtain ⟨l,vl⟩:=mesh_value hf hi.le
  obtain ⟨r,vr⟩:=mesh_value hf (show i+1≤2^n by omega)
  have br : 0<((vertex n i).2:ℝ):=by exact_mod_cast h.bp
  have dr : 0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast h.dp
  have qr : 0<(q:ℝ):=by exact_mod_cast h.qp
  have lo : point n i<(p:ℝ)/q:=(div_lt_div_iff₀ br qr).mpr (by
    simpa only [mul_comm (p:ℝ)] using (show ((vertex n i).1:ℝ)*q<(vertex n i).2*p by exact_mod_cast h.first))
  have up : (p:ℝ)/q<point n (i+1):=(div_lt_div_iff₀ qr dr).mpr (by exact_mod_cast h.last)
  have mem : (p:ℝ)/q∈Icc (0:ℝ) 1:=⟨l.1.trans lo.le,up.le.trans r.2⟩
  have inc:=Orbit.increasing hf
  rw [←vl,show ((i:ℝ)+1)/2^n=f (point n (i+1)) by simpa using vr.symm]
  exact ⟨inc l mem lo.le,inc mem r up.le⟩

end MinkowskiSeparation

namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
theorem mono_strict {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):StrictMonoOn f (Icc (0:ℝ) 1):=by
  intro x hx y hy xy
  have weak:=Orbit.increasing hf hx hy xy.le
  apply lt_of_le_of_ne weak
  intro eq
  obtain ⟨q,xq,qy⟩:=exists_rat_btwn xy
  have hq:(q:ℝ)∈Icc (0:ℝ) 1:=⟨hx.1.trans xq.le,qy.le.trans hy.2⟩
  have sign:0≤q.num:=Rat.num_nonneg.mpr (by exact_mod_cast hq.1)
  have rep:(q:ℝ)=(q.num.toNat:ℝ)/q.den:=by
    rw [show (q.num.toNat:ℝ)=(q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg sign,Rat.cast_def]
  have D:0<(q.den:ℝ):=by exact_mod_cast q.den_pos
  have fits:q.num.toNat≤q.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (div_le_one D).mp (rep ▸ hq.2)
  have img:=Orbit.question_eq hf q.num.toNat q.den q.den_pos fits
  rw [←rep] at img
  have left:=Orbit.increasing hf hx hq xq.le
  have right:=Orbit.increasing hf hq hy qy.le
  have same:f x=f q:=le_antisymm left (right.trans_eq eq.symm)
  have p:=Orbit.dyadic_fiber hf hq _ _ img
  have w:=Orbit.dyadic_fiber hf hx _ _ (same.trans img)
  exact xq.ne (w.trans p.symm)


end MinkowskiSeparation.LevelTest
namespace MinkowskiConstruction
open Set
open scoped unitInterval NNReal
noncomputable section

abbrev J := Set.Icc (0:ℝ) 1
abbrev E := C(J,ℝ)
def endpoints : Set E := {f | f 0=0 ∧ f 1=1}
abbrev F := ↥endpoints

private theorem closed_both : IsClosed endpoints :=
  (isClosed_eq (show Continuous (fun f:E => f 0) by fun_prop) continuous_const).inter
  (isClosed_eq (show Continuous (fun f:E => f 1) by fun_prop) continuous_const)

noncomputable instance : CompleteSpace F := closed_both.completeSpace_coe
instance : Nonempty F := ⟨⟨⟨Subtype.val,continuous_subtype_val⟩,rfl,rfl⟩⟩

def flip (x:J) : J := ⟨1-x,by constructor <;> linarith [x.property.1,x.property.2]⟩

def fold (x:J) : J := Set.projIcc 0 1 zero_le_one ((x:ℝ)/max (1-(x:ℝ)) x)

private theorem denominator (x:J) : 0 < max (1-(x:ℝ)) x := by
  have := le_max_left (1-(x:ℝ)) x
  have := le_max_right (1-(x:ℝ)) x
  linarith

private theorem fold_val (x:J) : (fold x:ℝ)=(x:ℝ)/max (1-(x:ℝ)) x := by
  apply congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show (x:ℝ)/max (1-(x:ℝ)) x∈Set.Icc 0 1 from
    ⟨div_nonneg x.property.1 (denominator x).le,(div_le_one (denominator x)).mpr (le_max_right _ _)⟩))

private theorem fold_cont : Continuous fold := by
  apply continuous_projIcc.comp
  exact continuous_subtype_val.div ((continuous_const.sub continuous_subtype_val).max continuous_subtype_val)
    (fun x => (denominator x).ne')

private theorem flip_cont : Continuous flip := (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem fold_mid {x:J} (h:(x:ℝ)=1-x) : fold x = 1 := by
  apply Subtype.ext
  rw [fold_val,max_eq_right h.ge]
  change (x:ℝ)/x=1
  exact div_self (by linarith)

private theorem flip_mid {x:J} (h:(x:ℝ)=1-x) : flip x=x := Subtype.ext h.symm

def raw (f:F) (x:J) : ℝ :=
  if (x:ℝ)≤1-x then f.val (fold x)/2 else 1-f.val (fold (flip x))/2

private theorem raw_cont (f:F) : Continuous (raw f) := by
  apply Continuous.if_le _ _ continuous_subtype_val (continuous_const.sub continuous_subtype_val)
  · intro x h
    rw [flip_mid h,fold_mid h,f.property.2]
    norm_num
  · exact (f.val.continuous.comp fold_cont).div_const _
  · exact continuous_const.sub ((f.val.continuous.comp (fold_cont.comp flip_cont)).div_const _)

private theorem fold_zero : fold 0=0 := by
  apply Subtype.ext
  rw [fold_val]
  norm_num
private theorem flip_one : flip 1=0 := by apply Subtype.ext; norm_num [flip]

def transfer (f:F) : F := ⟨⟨raw f,raw_cont f⟩,by
  constructor
  · change raw f 0=0
    norm_num [raw,fold_zero,f.property.1]
  · change raw f 1=1
    norm_num [raw,flip_one,fold_zero,f.property.1]⟩

private theorem shrink : ContractingWith (1/2:ℝ≥0) transfer := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  change dist (transfer f).val (transfer g).val ≤ _ * dist f.val g.val
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro x
  change dist (raw f x) (raw g x) ≤ _ * dist f.val g.val
  rw [raw,raw]
  split
  · have h:=ContinuousMap.dist_apply_le_dist (f:=f.val) (g:=g.val) (fold x)
    rw [Real.dist_eq] at h ⊢
    rw [←sub_div,abs_div]
    norm_num at *
    linarith
  · have h:=ContinuousMap.dist_apply_le_dist (f:=g.val) (g:=f.val) (fold (flip x))
    rw [dist_comm g.val f.val,Real.dist_eq] at h
    rw [Real.dist_eq,show 1-f.val (fold (flip x))/2-(1-g.val (fold (flip x))/2)=(g.val (fold (flip x))-f.val (fold (flip x)))/2 by ring,abs_div]
    norm_num at *
    linarith

def solution : F := shrink.fixedPoint transfer
theorem solution_eq (x:J) : solution.val x = raw solution x := by
  exact (congrArg (fun h:F => h.val x) shrink.fixedPoint_isFixedPt.eq).symm
end
end MinkowskiConstruction

namespace MinkowskiConstruction
open Set OMA.S_oeis_a048820
noncomputable section

private theorem left_value (x:J) (h:(x:ℝ)≤1-x) :
    solution.val x = solution.val (fold x)/2 := by
  rw [solution_eq x,raw,if_pos h]

private theorem right_value (x:J) (h:1-(x:ℝ)≤x) :
    solution.val x = 1-solution.val (fold (flip x))/2 := by
  rcases eq_or_lt_of_le h with eq|lt
  · rw [left_value x eq.ge,MinkowskiConstruction.flip_mid eq.symm,MinkowskiConstruction.fold_mid eq.symm,solution.property.2]
    norm_num
  · rw [solution_eq x,raw,if_neg (not_le.mpr lt)]

private theorem reflection (x:J) : solution.val (flip x)=1-solution.val x := by
  have invol : flip (flip x)=x:=by apply Subtype.ext;change 1-(1-(x:ℝ))=x;ring
  by_cases h : (x:ℝ)≤1-x
  · have j : 1-((flip x):ℝ)≤flip x:=by change 1-(1-(x:ℝ))≤1-x;linarith
    rw [right_value _ j,invol,left_value x h]
  · have j : ((flip x):ℝ)≤1-(flip x:ℝ):=by change 1-(x:ℝ)≤1-(1-x);linarith
    rw [left_value _ j,right_value x (not_le.mp h).le]
    ring

private theorem image_mem (x:J) : (x:ℝ)/(1+x)∈Icc (0:ℝ) 1 := by
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  exact ⟨div_nonneg x.property.1 den.le,(div_le_one den).mpr (by linarith)⟩

private theorem transform (x:J) : solution.val ⟨(x:ℝ)/(1+x),image_mem x⟩ = solution.val x/2 := by
  let y:J:=⟨(x:ℝ)/(1+x),image_mem x⟩
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  have low : (y:ℝ)≤1-y:=by
    change (x:ℝ)/(1+x)≤1-x/(1+x)
    have t : (x:ℝ)/(1+x)≤1/2:= (div_le_iff₀ den).mpr (by linarith [x.property.2])
    linarith
  have back : fold y=x:=by
    apply Subtype.ext
    rw [MinkowskiConstruction.fold_val,max_eq_left low]
    change (x:ℝ)/(1+x)/(1-x/(1+x))=x
    have nz : 1-(x:ℝ)/(1+x)≠0:=by
      have t:=(image_mem x).1
      change (x:ℝ)/(1+x)≤1-x/(1+x) at low
      linarith
    field_simp
    <;> ring
  change solution.val y=solution.val x/2
  rw [left_value y low,back]

def minkowski (x:ℝ) : ℝ := solution.val (projIcc (0:ℝ) 1 zero_le_one x)
private theorem evaluate {x:ℝ} (h:x∈Icc (0:ℝ) 1) : minkowski x=solution.val ⟨x,h⟩ := by
  rw [minkowski,projIcc_of_mem zero_le_one h]

theorem exists_question : IsMinkowskiQuestionMark minkowski := by
  refine ⟨(solution.val.continuous.comp continuous_projIcc).continuousOn,?_,?_,?_,?_⟩
  · exact (evaluate (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.1
  · exact (evaluate (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.2
  · intro x hx
    have hm : 1-x∈Icc (0:ℝ) 1:=(flip ⟨x,hx⟩).property
    rw [evaluate hm,evaluate hx]
    exact reflection ⟨x,hx⟩
  · intro x hx
    rw [evaluate (image_mem ⟨x,hx⟩),evaluate hx]
    exact transform ⟨x,hx⟩
end
end MinkowskiConstruction

namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Jump

theorem dyadic_near_track {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N h : ℕ}
    (fit : J ≤ 2^N) (early : h ≤ N) (gap : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    ∃ i : ℕ,i < 2^h ∧ Track (mesh h i) ((J:ℝ)/2^N) := by
  let y:ℝ:=(J:ℝ)/2^N
  let S:ℕ:=2^(N-h)
  have scale : 2^h*S=2^N:=by dsimp[S];rw [←pow_add,Nat.add_sub_of_le early]
  have sr:((2:ℝ)^h)*(S:ℝ)=2^N:=by exact_mod_cast scale
  have pos:0 < (2:ℝ)^N:=by positivity
  have exp:(2:ℝ)^N*y=J:=by dsimp[y];field_simp
  have unit:y∈Icc (0:ℝ) 1:=⟨by dsimp[y];positivity,(div_le_one pos).mpr (by exact_mod_cast fit)⟩
  obtain ⟨i,hi,l,r,ly,ry⟩:=locate hf unit h
  have close:|(2:ℝ)^N*f y-J|<1:=by
    rw [←exp,←mul_sub,abs_mul,abs_of_pos pos]
    have h:=(lt_div_iff₀ pos).mp gap
    change |f y-y| * 2^N < 1 at h
    linarith only [h]
  obtain ⟨ll,rr⟩:=abs_lt.mp close
  have sp:0 < (S:ℝ):=by dsimp[S];positivity
  have left:((i:ℝ)*S) < J+1:=by
    have a:=mul_le_mul_of_nonneg_right ly sp.le
    linarith only [a,rr,congrArg (fun t:ℝ=>t*f y) sr]
  have right:(J:ℝ) < ((i:ℝ)+1)*S+1:=by
    have a:=mul_le_mul_of_nonneg_right ry sp.le
    linarith only [a,ll,congrArg (fun t:ℝ=>t*f y) sr]
  have ln : i*S ≤ J:=by exact Nat.le_of_lt_succ (by exact_mod_cast left)
  have rn : J ≤ (i+1)*S:=by exact Nat.le_of_lt_succ (by exact_mod_cast right)
  have ly' : (i:ℝ) ≤ (2:ℝ)^h*y:=by
    apply (mul_le_mul_iff_left₀ sp).mp
    have h:(i:ℝ)*S ≤ J:=by exact_mod_cast ln
    linarith only [h,exp,congrArg (fun t:ℝ=>t*y) sr]
  have ry' : (2:ℝ)^h*y ≤ (i:ℝ)+1:=by
    apply (mul_le_mul_iff_left₀ sp).mp
    have h:(J:ℝ) ≤ ((i:ℝ)+1)*S:=by exact_mod_cast rn
    linarith only [h,exp,congrArg (fun t:ℝ=>t*y) sr]
  have b:0 < ((vertex h i).2:ℝ):=by exact_mod_cast positive h i
  have d:0 < ((vertex h (i+1)).2:ℝ):=by exact_mod_cast positive h (i+1)
  exact ⟨i,hi,(div_le_iff₀ b).mp l,(le_div_iff₀ d).mp r,by change (i:ℝ) ≤ ((2^h:ℕ):ℝ)*y;simpa using ly',by change ((2^h:ℕ):ℝ)*y ≤ (i:ℝ)+1;simpa using ry'⟩

theorem touch_at_window {s : Box} {y : ℝ} (track : Track s y) (win : (27549:ℝ) ≤ 65536*y ∧ 65536*y ≤ 27550) : Touch s := by
  obtain ⟨_,_,l,r⟩:=track
  have lo:=mul_le_mul_of_nonneg_left win.1 (Nat.cast_nonneg (α:=ℝ) s.m)
  have hi:=mul_le_mul_of_nonneg_left win.2 (Nat.cast_nonneg (α:=ℝ) s.m)
  constructor
  · exact_mod_cast (by nlinarith only [lo,r] : (27549:ℝ)*s.m ≤ 65536*((s.j:ℝ)+1))
  · exact_mod_cast (by nlinarith only [hi,l] : (65536:ℝ)*s.j ≤ 27550*s.m)

theorem nested_step_exclusion {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {s : Box} (lock_ : Locked s)
    {h H I : ℕ} (hm : s.m=2^h) (L : I*s.b < (2^H)*s.a) (R : (2^H)*s.c < (I+1)*s.d)
    {N J : ℕ} (low : h ≤ N) (high : N ≤ H) (fit : J ≤ 2^N)
    (win : (27549:ℝ) ≤ 65536*((J:ℝ)/2^N) ∧ 65536*((J:ℝ)/2^N) ≤ 27550) :
    1/(2:ℝ)^N ≤ |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| := by
  by_contra! close
  let y:ℝ:=(J:ℝ)/2^N
  obtain ⟨i,ok,track⟩:=dyadic_near_track hf fit low close
  obtain ⟨eq,unique⟩:=locked_depth lock_ hm
  have ind:=unique i ok (live_of_track ⟨track,touch_at_window track win⟩)
  rw [ind,←eq] at track
  have bp:0 < (s.b:ℝ):=by rw [eq];exact_mod_cast positive h s.j
  have dp:0 < (s.d:ℝ):=by rw [eq];exact_mod_cast positive h (s.j+1)
  have LL:(I:ℝ)*s.b < (2:ℝ)^H*s.a:=by exact_mod_cast L
  have RR:(2:ℝ)^H*s.c < ((I:ℝ)+1)*s.d:=by exact_mod_cast R
  have mp:0 ≤ (2:ℝ)^H:=by positivity
  have a:(I:ℝ) < (2:ℝ)^H*y:=(mul_lt_mul_iff_left₀ bp).mp (by
    nlinarith only [LL,mul_le_mul_of_nonneg_left track.1 mp])
  have b:(2:ℝ)^H*y < (I:ℝ)+1:=(mul_lt_mul_iff_left₀ dp).mp (by
    nlinarith only [RR,mul_le_mul_of_nonneg_left track.2.1 mp])
  have hr:H=N+(H-N):=by omega
  have e:(2:ℝ)^H*y=((2^(H-N)*J:ℕ):ℝ):=by
    dsimp[y];nth_rw 1 [hr];rw [pow_add];push_cast;field_simp
  rw [e] at a b
  have A:I < 2^(H-N)*J:=by exact_mod_cast a
  have B:2^(H-N)*J < I+1:=by exact_mod_cast b
  omega

end MinkowskiSeparation.CenterGrowth

namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def seedHits (s : Box) : Prop := 5*s.m ≤ 12*(s.j+1) ∧ 7*s.j ≤ 3*s.m ∧
    s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m
instance (s : Box) : Decidable (seedHits s):=by unfold seedHits;infer_instance

theorem seed_hits_of_track {s : Box} {x : ℝ} (track : Track s x) (win : x∈Ioo (5/12:ℝ) (3/7)) : seedHits s := by
  obtain ⟨a,c,l,r⟩:=track
  have low:(5:ℝ) ≤ 12*x:=by linarith only [win.1]
  have high:(7:ℝ)*x ≤ 3:=by linarith only [win.2]
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (by nlinarith only [r,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) s.m)] :
      (5:ℝ)*s.m ≤ 12*((s.j:ℝ)+1))
  · exact_mod_cast (by nlinarith only [l,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) s.m)] :
      (7:ℝ)*s.j ≤ 3*s.m)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) s.m),
      mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) s.b)] : (s.a:ℝ)*s.m ≤ ((s.j:ℝ)+1)*s.b)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) s.m),
      mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) s.d)] : (s.j:ℝ)*s.d ≤ (s.c:ℝ)*s.m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_at_twelve : (Finset.Icc 1705 1756).filter (fun i=>seedHits (mesh 12 i))={1721} := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_at_sixteen : (Finset.Icc 27535 27552).filter (fun i=>seedHits (mesh 16 i))={27549} := by decide +kernel

theorem seed_for_small_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N : ℕ}
    (deep : 16 ≤ N) (win : (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7))
    (near : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    27549 ≤ 65536*((J:ℝ)/2^N) ∧ 65536*((J:ℝ)/2^N) ≤ 27550 := by
  have fit:J ≤ 2^N:=by exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^N)).mp (win.2.trans_le (by norm_num)).le
  obtain ⟨j,_,small⟩:=dyadic_near_track hf fit (show 12 ≤ N by omega) near
  have good:=seed_hits_of_track small win
  have l:=good.1
  have r:=good.2.1
  change 5*4096 ≤ 12*(j+1) at l
  change 7*j ≤ 3*4096 at r
  have first:j∈(Finset.Icc 1705 1756).filter (fun j=>seedHits (mesh 12 j)):=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,good⟩
  rw [seed_at_twelve,Finset.mem_singleton] at first
  subst j
  let y:ℝ:=(J:ℝ)/2^N
  have A:(1721:ℝ) ≤ 4096*y:=small.2.2.1
  have B:(4096:ℝ)*y ≤ 1721+1:=small.2.2.2
  obtain ⟨i,_,track⟩:=dyadic_near_track hf fit deep near
  have hit:=seed_hits_of_track track win
  have C:(i:ℝ) ≤ 65536*y:=track.2.2.1
  have D:(65536:ℝ)*y ≤ (i:ℝ)+1:=track.2.2.2
  have low:27535 ≤ i:=by exact_mod_cast (by linarith only [A,D] : (27535:ℝ) ≤ i)
  have high:i ≤ 27552:=by exact_mod_cast (by linarith only [B,C] : (i:ℝ) ≤ 27552)
  have mem:i∈(Finset.Icc 27535 27552).filter (fun j=>seedHits (mesh 16 j)):=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low,high⟩,hit⟩
  rw [seed_at_sixteen,Finset.mem_singleton] at mem
  subst i
  change 27549 ≤ 65536*y ∧ 65536*y ≤ 27550
  exact ⟨C,by norm_num at D;exact D⟩

end MinkowskiSeparation.CenterGrowth

namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump OMA.S_oeis_a048820 Set

def stepsFrom (a b : ℕ) : Prop := ∀ (f : ℝ → ℝ), IsMinkowskiQuestionMark f → ∀ N J : ℕ,
    a ≤ N → N ≤ b → (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7) →
    1/(2:ℝ)^N ≤ |f ((J:ℝ)/2^N)-(J:ℝ)/2^N|

theorem steps_join {a b c : ℕ} (l : stepsFrom a b) (r : stepsFrom b c) : stepsFrom a c := by
  intro f hf N J lo hi win
  by_cases h:N ≤ b
  · exact l f hf N J lo h win
  · exact r f hf N J (Nat.le_of_not_ge h) hi win

theorem steps_in_gap {s : Box} {h H I : ℕ} (deep : 16 ≤ h) (lock_ : Locked s)
    (hm : s.m=2^h) (L : I*s.b < (2^H)*s.a) (R : (2^H)*s.c < (I+1)*s.d) : stepsFrom h H := by
  intro f hf N J lo hi win
  by_contra! near
  have local_:=seed_for_small_step hf (deep.trans lo) win near
  have bound:J ≤ 2^N:=by
    exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^N)).mp (win.2.trans_le (by norm_num)).le
  exact (not_lt_of_ge (nested_step_exclusion hf lock_ hm L R lo hi bound local_)) near

theorem steps_of_nesting {s t : Box} {h H : ℕ} (deep : 16 ≤ h) (lock_ : Locked s)
    (hm : s.m=2^h) (target : t.m=2^H) (nest : Nested s t) : stepsFrom h H := by
  obtain ⟨_,l,r⟩:=nest
  rw [target] at l r
  exact steps_in_gap deep lock_ hm l r

end MinkowskiSeparation.CenterGrowth

namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def seedBoxes : ℕ → List Box
  | 0=>[mesh 0 0]
  | n+1=>((seedBoxes n).flatMap (fun s=>[s.left,s.right])).filter (fun s=>decide (seedHits s))

theorem left_track_parent {s : Box} {x : ℝ} (h : Track s.left x) : Track s x := by
  obtain ⟨a,c,l,r⟩:=h
  simp only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a c l r
  exact ⟨a,by nlinarith only [a,c],by nlinarith only [l],by nlinarith only [r]⟩

theorem right_track_parent {s : Box} {x : ℝ} (h : Track s.right x) : Track s x := by
  obtain ⟨a,c,l,r⟩:=h
  simp only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a c l r
  exact ⟨by nlinarith only [a,c],c,by nlinarith only [l],by nlinarith only [r]⟩

theorem track_in_boxes {x : ℝ} (win : x∈Ioo (5/12:ℝ) (3/7)) {n i : ℕ}
    (fit : i < 2^n) (track : Track (mesh n i) x) : mesh n i∈seedBoxes n := by
  induction n generalizing i with
  | zero=>have eq:i=0:=by simpa using fit
          simp [eq,seedBoxes]
  | succ n ih=>
    apply List.mem_filter.mpr
    refine ⟨?_,by simpa using seed_hits_of_track track win⟩
    have k:i/2 < 2^n:=by rw [pow_succ] at fit;omega
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · have e:mesh (n+1) i=(mesh n (i/2)).left:=by nth_rw 1 [show i=2*(i/2) by omega];exact mesh_left .. 
      rw [e] at track ⊢
      exact List.mem_flatMap.mpr ⟨_,ih k (left_track_parent track),by simp⟩
    · have e:mesh (n+1) i=(mesh n (i/2)).right:=by nth_rw 1 [show i=2*(i/2)+1 by omega];exact mesh_right .. 
      rw [e] at track ⊢
      exact List.mem_flatMap.mpr ⟨_,ih k (right_track_parent track),by simp⟩

def vertexCandidate (s : Box) (J : ℕ) : Prop := J%2=1 ∧ 5*s.m < 12*J ∧ 7*J < 3*s.m ∧
    s.a*s.m ≤ J*s.b ∧ J*s.d ≤ s.c*s.m
instance (s : Box) (j : ℕ) : Decidable (vertexCandidate s j):=by unfold vertexCandidate;infer_instance

def rowCandidates (n : ℕ) : List (ℕ×ℕ) := (seedBoxes n).flatMap (fun s=>
  (([s.j,s.j+1].filter (fun J=>decide (vertexCandidate s J))).map (fun j=>(n,j))))

theorem small_step_in_row {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N : ℕ} (odd : J%2=1)
    (win : (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7)) (near : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    (N,J)∈rowCandidates N := by
  have M:0 < (2:ℝ)^N:=by positivity
  have fit:J ≤ 2^N:=by exact_mod_cast (div_le_one M).mp (win.2.trans_le (by norm_num)).le
  obtain ⟨i,ok,track⟩:=dyadic_near_track hf fit le_rfl near
  let s:=mesh N i
  have m:s.m=2^N:=rfl
  have j:s.j=i:=rfl
  have Mp:0 < (s.m:ℝ):=by rw [m];positivity
  let y:ℝ:=(J:ℝ)/2^N
  have e:(s.m:ℝ)*y=J:=by rw [m];dsimp[y];push_cast;field_simp
  have t:Track s y:=track
  obtain ⟨a,c,l,r⟩:=t
  rw [e] at l r
  have il:s.j ≤ J:=by exact_mod_cast l
  have ir:J ≤ s.j+1:=by exact_mod_cast r
  have good:vertexCandidate s J:=by
    refine ⟨odd,?_,?_,?_,?_⟩
    · rw [m];exact_mod_cast (by linarith only [(div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) M).mp win.1] : (5:ℝ)*2^N < 12*J)
    · rw [m];exact_mod_cast (by linarith only [(div_lt_div_iff₀ M (by norm_num : (0:ℝ) < 7)).mp win.2] : (7:ℝ)*J < 3*2^N)
    · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right a Mp.le,congrArg (fun k:ℝ=>k*s.b) e] : (s.a:ℝ)*s.m ≤ J*s.b)
    · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right c Mp.le,congrArg (fun k:ℝ=>k*s.d) e] : (J:ℝ)*s.d ≤ s.c*s.m)
  refine List.mem_flatMap.mpr ⟨s,track_in_boxes win ok track,List.mem_map.mpr ⟨J,List.mem_filter.mpr ⟨?_,by simpa using good⟩,rfl⟩⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

def fiveReturns : List (ℕ×ℕ) := [(6,27),(10,431),(11,861),(15,13775),(17,55099)]

theorem early_table : (List.range 18).flatMap rowCandidates=fiveReturns := by decide +kernel

theorem early_step_list {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {J N : ℕ} (odd : J%2=1)
    (early : N < 18) (win : (J:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7)) (near : |f ((J:ℝ)/2^N)-(J:ℝ)/2^N| < 1/(2:ℝ)^N) :
    (N,J)∈fiveReturns := by
  rw [←early_table]
  exact List.mem_flatMap.mpr ⟨N,List.mem_range.mpr early,small_step_in_row hf odd win near⟩

end MinkowskiSeparation.CenterGrowth

namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

private theorem piece22 : stepsFrom 18 22 :=
  steps_of_nesting (s:=initialCell18) (t:=initialCell22) (by decide) locked18 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps22 : stepsFrom 18 22 := piece22

private theorem piece24 : stepsFrom 22 24 :=
  steps_of_nesting (s:=initialCell22) (t:=initialCell24) (by decide) locked22 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps24 : stepsFrom 18 24 := steps_join certifiedSteps22 piece24

private theorem piece28 : stepsFrom 24 28 :=
  steps_of_nesting (s:=initialCell24) (t:=initialCell28) (by decide) locked24 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps28 : stepsFrom 18 28 := steps_join certifiedSteps24 piece28

private theorem piece30 : stepsFrom 28 30 :=
  steps_of_nesting (s:=initialCell28) (t:=initialCell30) (by decide) locked28 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps30 : stepsFrom 18 30 := steps_join certifiedSteps28 piece30

private theorem piece35 : stepsFrom 30 35 :=
  steps_of_nesting (s:=initialCell30) (t:=initialCell35) (by decide) locked30 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps35 : stepsFrom 18 35 := steps_join certifiedSteps30 piece35

private theorem piece40 : stepsFrom 35 40 :=
  steps_of_nesting (s:=initialCell35) (t:=initialCell40) (by decide) locked35 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps40 : stepsFrom 18 40 := steps_join certifiedSteps35 piece40

private theorem piece41 : stepsFrom 40 41 :=
  steps_of_nesting (s:=initialCell40) (t:=initialCell41) (by decide) locked40 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps41 : stepsFrom 18 41 := steps_join certifiedSteps40 piece41

private theorem piece45 : stepsFrom 41 45 :=
  steps_of_nesting (s:=initialCell41) (t:=initialCell45) (by decide) locked41 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps45 : stepsFrom 18 45 := steps_join certifiedSteps41 piece45

private theorem piece49 : stepsFrom 45 49 :=
  steps_of_nesting (s:=initialCell45) (t:=initialCell49) (by decide) locked45 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps49 : stepsFrom 18 49 := steps_join certifiedSteps45 piece49

private theorem piece54 : stepsFrom 49 54 :=
  steps_of_nesting (s:=initialCell49) (t:=initialCell54) (by decide) locked49 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps54 : stepsFrom 18 54 := steps_join certifiedSteps49 piece54

private theorem piece62 : stepsFrom 54 62 :=
  steps_of_nesting (s:=initialCell54) (t:=initialCell62) (by decide) locked54 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps62 : stepsFrom 18 62 := steps_join certifiedSteps54 piece62

private theorem piece70 : stepsFrom 62 70 :=
  steps_of_nesting (s:=initialCell62) (t:=initialCell70) (by decide) locked62 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps70 : stepsFrom 18 70 := steps_join certifiedSteps62 piece70

end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

private theorem piece80 : stepsFrom 70 80 :=
  steps_of_nesting (s:=initialCell70) (t:=initialCell80) (by decide) locked70 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps80 : stepsFrom 18 80 := steps_join certifiedSteps70 piece80

private theorem piece92 : stepsFrom 80 92 :=
  steps_of_nesting (s:=initialCell80) (t:=initialCell92) (by decide) locked80 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps92 : stepsFrom 18 92 := steps_join certifiedSteps80 piece92

private theorem piece107 : stepsFrom 92 107 :=
  steps_of_nesting (s:=initialCell92) (t:=initialCell107) (by decide) locked92 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps107 : stepsFrom 18 107 := steps_join certifiedSteps92 piece107

private theorem piece126 : stepsFrom 107 126 :=
  steps_of_nesting (s:=initialCell107) (t:=initialCell126) (by decide) locked107 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps126 : stepsFrom 18 126 := steps_join certifiedSteps107 piece126

private theorem piece148 : stepsFrom 126 148 :=
  steps_of_nesting (s:=initialCell126) (t:=initialCell148) (by decide) locked126 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps148 : stepsFrom 18 148 := steps_join certifiedSteps126 piece148

private theorem piece174 : stepsFrom 148 174 :=
  steps_of_nesting (s:=initialCell148) (t:=initialCell174) (by decide) locked148 (by decide +kernel) (by decide +kernel)
    (by unfold Nested;decide +kernel)

theorem certifiedSteps174 : stepsFrom 18 174 := steps_join certifiedSteps148 piece174

end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
theorem generated_step_chain (hs:List ℕ) {s t:Box} {a:ℕ} (ls:Locked s) (rs:Reach s)
    (hm:s.m=2^a) (deep:16≤a) (prior:stepsFrom 18 a) (ok:blockJumps hs s=some t):
    ∃b:ℕ,t.m=2^b ∧ 16≤b ∧ Locked t ∧ stepsFrom 18 b:=by
  induction hs generalizing s a with
  | nil=>
    cases ok
    exact ⟨a,hm,deep,ls,prior⟩
  | cons h tail ih=>
    simp only [blockJumps] at ok
    split at ok
    · rename_i nested
      have rt:Reach (blockJump s h):=block_valid _ _ _ s rs
      obtain ⟨b,i,hi,eq⟩:=rt
      have target:(blockJump s h).m=2^b:=by rw [eq];rfl
      have le:a≤b:=by
        by_contra! lt
        have bad:(2:ℕ)^b<2^a:=Nat.pow_lt_pow_right (by decide) lt
        rw [←hm,←target] at bad
        exact bad.not_ge nested.1
      have step:=steps_of_nesting deep ls hm target nested
      exact ih (lock ls ⟨b,i,hi,eq⟩ nested) ⟨b,i,hi,eq⟩ target (deep.trans le) (steps_join prior step) ok
    · contradiction

theorem generated_step_range {ds:List ℕ} {n:ℕ} (ok:blockPrefix ds n=true):stepsFrom 18 n:=by
  unfold blockPrefix at ok
  split at ok
  · rename_i s eq
    have m:initialCell174.m=2^174:=by decide +kernel
    have rs:Reach initialCell174:=⟨174,initialCell174.j,by decide +kernel,(locked_depth locked174 m).1⟩
    obtain ⟨b,scale,deep,ls,ss⟩:=generated_step_chain ds locked174 rs m (by decide) certifiedSteps174 eq
    obtain ⟨_,_,l,r⟩:=of_decide_eq_true ok
    exact steps_join ss (steps_in_gap deep ls scale l r)
  · contradiction
end MinkowskiSeparation.CenterGrowth

namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open Set
theorem seed_open {n j:ℕ} (x:((j:ℝ)/2^n)∈Icc (5/12:ℝ) (3/7)):((j:ℝ)/2^n)∈Ioo (5/12:ℝ) (3/7):=by
  have pos:0<(2:ℝ)^n:=by positivity
  refine ⟨lt_of_le_of_ne x.1 ?_,lt_of_le_of_ne x.2 ?_⟩
  · intro e
    have h:5*2^n=j*12:=by exact_mod_cast (div_eq_div_iff (by norm_num : (12:ℝ)≠0) pos.ne').mp e
    have d:3∣5*2^n:=⟨j*4,by omega⟩
    have no:¬(3∣2^n):=fun h=> (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    rcases Nat.prime_three.dvd_mul.mp d with z|z
    · exact (by decide : ¬3∣5) z
    · exact no z
  · intro e
    have h:j*7=3*2^n:=by exact_mod_cast (div_eq_div_iff pos.ne' (by norm_num : (7:ℝ)≠0)).mp e
    have d:7∣3*2^n:=⟨j,by omega⟩
    have prime:Nat.Prime 7:=by decide
    rcases prime.dvd_mul.mp d with z|z
    · exact (by decide : ¬7∣3) z
    · exact (by decide : ¬7∣2) (prime.dvd_of_dvd_pow z)


end MinkowskiSeparation.MixedGrowth.LocalSplit
namespace MinkowskiSeparation.CenterGrowth
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem near_in_parent {n i:ℕ} (fit:i<2^n)
    (l:2*2^n*(mesh n i).a<(2*i+1)*(mesh n i).b)
    (r:(2*i+1)*(mesh n i).d<2*2^n*(mesh n i).c)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    |f z-z|<1/(2:ℝ)^(n+1):=by
  let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
  have mp:0<(2:ℝ)^(n+1):=by positivity
  have b:0<((mesh n i).b:ℝ):=by exact_mod_cast positive n i
  have d:0<((mesh n i).d:ℝ):=by exact_mod_cast positive n (i+1)
  have A:point n i<z:=(div_lt_div_iff₀ b mp).mpr (by
    rw [pow_succ];exact_mod_cast (show (mesh n i).a*(2^n*2)<(2*i+1)*(mesh n i).b by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using l))
  have B:z<point n (i+1):=(div_lt_div_iff₀ mp d).mpr (by
    rw [pow_succ];exact_mod_cast (show (2*i+1)*(mesh n i).d<(mesh n i).c*(2^n*2) by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using r))
  obtain ⟨ma,fa⟩:=mesh_value hf fit.le
  obtain ⟨mb,fb⟩:=mesh_value hf (Nat.succ_le_of_lt fit)
  have mem:z∈Icc (0:ℝ) 1:=⟨ma.1.trans A.le,B.le.trans mb.2⟩
  have left:=LevelTest.mono_strict hf ma mem A
  have right:=LevelTest.mono_strict hf mem mb B
  rw [fa] at left;rw [fb] at right
  change |f z-z|<1/(2:ℝ)^(n+1)
  have expr:(2:ℝ)^(n+1)*z=((2*i+1:ℕ):ℝ):=mul_div_cancel₀ _ mp.ne'
  have lo:((i:ℝ)/2^n)*(2:ℝ)^(n+1)=2*i:=by rw [pow_succ];field_simp
  have hi:(((i+1:ℕ):ℝ)/2^n)*(2:ℝ)^(n+1)=2*(i+1):=by rw [pow_succ];push_cast;field_simp
  have u:=mul_lt_mul_of_pos_right left mp
  have v:=mul_lt_mul_of_pos_right right mp
  rw [lo] at u;rw [hi] at v
  push_cast at expr
  apply (lt_div_iff₀ mp).mpr
  rw [←abs_of_pos mp,←abs_mul,abs_lt]
  rw [sub_mul,mul_comm z _,expr]
  constructor <;> linarith

theorem generated_census {ds:List ℕ} {H n i:ℕ} (ok:blockPrefix ds H=true) (early:n+1≤H)
    (fit:i<2^n) (l:2*2^n*(mesh n i).a<(2*i+1)*(mesh n i).b)
    (r:(2*i+1)*(mesh n i).d<2*2^n*(mesh n i).c)
    (seed:5*2^(n+1)≤12*(2*i+1) ∧ 7*(2*i+1)≤3*2^(n+1)):
    (n,i)∈([(5,13),(9,215),(10,430),(14,6887),(16,27549)]:List (ℕ×ℕ)):=by
  have hf:=MinkowskiConstruction.exists_question
  have mp:0<(2:ℝ)^(n+1):=by positivity
  have lo:(5:ℝ)*2^(n+1)≤12*((2*i+1:ℕ):ℝ):=by exact_mod_cast seed.1
  have hi:(7:ℝ)*((2*i+1:ℕ):ℝ)≤3*2^(n+1):=by exact_mod_cast seed.2
  have mem:((2*i+1:ℕ):ℝ)/2^(n+1)∈Icc (5/12:ℝ) (3/7):=⟨(div_le_div_iff₀ (by norm_num) mp).mpr (by linarith only [lo,mul_comm (12:ℝ) ((2*i+1:ℕ):ℝ)]),
    (div_le_div_iff₀ mp (by norm_num)).mpr (by linarith only [hi,mul_comm (7:ℝ) ((2*i+1:ℕ):ℝ)])⟩
  have win:=MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open mem
  have close:=near_in_parent fit l r hf
  by_cases short:n+1<18
  · have h:=early_step_list hf (J:=2*i+1) (by omega) short win close
    simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
    omega
  · exact False.elim ((generated_step_range ok _ hf (n+1) (2*i+1) (by omega) early win).not_gt close)
end MinkowskiSeparation.CenterGrowth

namespace MinkowskiPackedMidpoint
open MinkowskiLocalSlopes.Mesh
private def vertexCode:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
private theorem vertexCode_eq (n i:ℕ):vertexCode n i=vertex n i:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    change (if i%2=0 then vertexCode n (i/2) else ((vertexCode n (i/2)).1+(vertexCode n (i/2+1)).1,(vertexCode n (i/2)).2+(vertexCode n (i/2+1)).2)) = _
    rw [vertex]
    split <;> simp only [ih,add]


end MinkowskiPackedMidpoint
open MinkowskiSeparation MinkowskiSeparation.CenterGrowth MinkowskiPackedMidpoint
private theorem packed_census {ds:List ℕ} {H:ℕ} (ok:blockPrefix ds H=true) (limit:22865466≤H):OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1.H2:=by
  unfold OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1.H2
  dsimp only
  intro n i cand bound seed
  obtain ⟨fit,_,_,l,r,_⟩:=cand
  change 2*2^n*(vertexCode n i).1<(2*i+1)*(vertexCode n i).2 at l
  change (2*i+1)*(vertexCode n (i+1)).2<2*2^n*(vertexCode n (i+1)).1 at r
  rw [vertexCode_eq] at l r
  exact generated_census ok (bound.trans limit) fit l r seed

namespace MinkowskiSeparation.CenterGrowth
private abbrev Coords:=ℕ×ℕ×ℕ×ℕ×ℕ×ℕ
private def pack (s:Box):Coords:=(s.a,s.b,s.c,s.d,s.j,s.m)
private def unpack (c:Coords):Box:=⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,c.2.2.2.2.2⟩
private def snapshot (ds:List ℕ) (s:Box):Coords:=pack ((blockJumps ds s).getD initialCell174)
private theorem from_journey (ds:List ℕ) (n:ℕ) (s:Box)
    (route:blockJumps ds initialCell174=some s) (hit:containsAddress s n=true):blockPrefix ds n=true:=by
  unfold blockPrefix;rw [route];exact hit
private theorem continue_jumps {ds:List ℕ} {s t:Box} (ok:blockJumps ds s=some t) (rest:List ℕ):
    blockJumps (ds++rest) s=blockJumps rest t:=by
  induction ds generalizing s with
  | nil=>simp only [blockJumps,Option.some.injEq] at ok;subst t;rfl
  | cons h ds ih=>
    simp only [blockJumps] at ok
    split at ok
    · rename_i nested
      simp only [List.cons_append,blockJumps,if_pos nested]
      exact ih ok
    · contradiction
private def widths0:List ℕ:=[29,32,35,39,42,47,51,56,62,68,75,83,91,100,110,121,133,146,161,177,195,214,236,259,285,314,345,380,418,459,505,556,611,672,740,171,819,901,991,1090,1199,1319,1451,1596,1755,1931,2124,2336,2570,2827,3110,3421,3763,4139,4553]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state0:Coords:=eval% (snapshot widths0 initialCell174)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump0:blockJumps widths0 initialCell174=some (unpack state0):=by decide +kernel
private def widths1:List ℕ:=[5008,5509,6060,6666,7333,8066,8872,9760,10736,11809,12990,14289,15718,17290,19019]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state1:Coords:=eval% (snapshot widths1 (unpack state0))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump1:blockJumps widths1 (unpack state0)=some (unpack state1):=by decide +kernel
private def widths2:List ℕ:=[20921,23013,25314,27846,30630,33693,37062,40769]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state2:Coords:=eval% (snapshot widths2 (unpack state1))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump2:blockJumps widths2 (unpack state1)=some (unpack state2):=by decide +kernel
private def widths3:List ℕ:=[44846,49330,54263,59689,65658]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state3:Coords:=eval% (snapshot widths3 (unpack state2))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump3:blockJumps widths3 (unpack state2)=some (unpack state3):=by decide +kernel
private def widths4:List ℕ:=[72224]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state4:Coords:=eval% (snapshot widths4 (unpack state3))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump4:blockJumps widths4 (unpack state3)=some (unpack state4):=by decide +kernel
private def widths5:List ℕ:=[79447]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state5:Coords:=eval% (snapshot widths5 (unpack state4))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump5:blockJumps widths5 (unpack state4)=some (unpack state5):=by decide +kernel
private def widths6:List ℕ:=[87391]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state6:Coords:=eval% (snapshot widths6 (unpack state5))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump6:blockJumps widths6 (unpack state5)=some (unpack state6):=by decide +kernel
private def widths7:List ℕ:=[96130]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state7:Coords:=eval% (snapshot widths7 (unpack state6))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump7:blockJumps widths7 (unpack state6)=some (unpack state7):=by decide +kernel
private def widths8:List ℕ:=[105743]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state8:Coords:=eval% (snapshot widths8 (unpack state7))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump8:blockJumps widths8 (unpack state7)=some (unpack state8):=by decide +kernel
private def widths9:List ℕ:=[116318]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state9:Coords:=eval% (snapshot widths9 (unpack state8))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump9:blockJumps widths9 (unpack state8)=some (unpack state9):=by decide +kernel
private def widths10:List ℕ:=[127949]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state10:Coords:=eval% (snapshot widths10 (unpack state9))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump10:blockJumps widths10 (unpack state9)=some (unpack state10):=by decide +kernel
private def widths11:List ℕ:=[140744]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state11:Coords:=eval% (snapshot widths11 (unpack state10))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump11:blockJumps widths11 (unpack state10)=some (unpack state11):=by decide +kernel
private def widths12:List ℕ:=[154819]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state12:Coords:=eval% (snapshot widths12 (unpack state11))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump12:blockJumps widths12 (unpack state11)=some (unpack state12):=by decide +kernel
private def widths13:List ℕ:=[170301]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state13:Coords:=eval% (snapshot widths13 (unpack state12))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump13:blockJumps widths13 (unpack state12)=some (unpack state13):=by decide +kernel
private def widths14:List ℕ:=[126693]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state14:Coords:=eval% (snapshot widths14 (unpack state13))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump14:blockJumps widths14 (unpack state13)=some (unpack state14):=by decide +kernel
private def widths15:List ℕ:=[200000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state15:Coords:=eval% (snapshot widths15 (unpack state14))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump15:blockJumps widths15 (unpack state14)=some (unpack state15):=by decide +kernel
private def widths16:List ℕ:=[220000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state16:Coords:=eval% (snapshot widths16 (unpack state15))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump16:blockJumps widths16 (unpack state15)=some (unpack state16):=by decide +kernel
private def widths17:List ℕ:=[242000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state17:Coords:=eval% (snapshot widths17 (unpack state16))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump17:blockJumps widths17 (unpack state16)=some (unpack state17):=by decide +kernel
private def widths18:List ℕ:=[266200]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state18:Coords:=eval% (snapshot widths18 (unpack state17))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump18:blockJumps widths18 (unpack state17)=some (unpack state18):=by decide +kernel
private def widths19:List ℕ:=[71795]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state19:Coords:=eval% (snapshot widths19 (unpack state18))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump19:blockJumps widths19 (unpack state18)=some (unpack state19):=by decide +kernel
private def widths20:List ℕ:=[300000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state20:Coords:=eval% (snapshot widths20 (unpack state19))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump20:blockJumps widths20 (unpack state19)=some (unpack state20):=by decide +kernel
private def widths21:List ℕ:=[330000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state21:Coords:=eval% (snapshot widths21 (unpack state20))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump21:blockJumps widths21 (unpack state20)=some (unpack state21):=by decide +kernel
private def widths22:List ℕ:=[363000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state22:Coords:=eval% (snapshot widths22 (unpack state21))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump22:blockJumps widths22 (unpack state21)=some (unpack state22):=by decide +kernel
private def widths23:List ℕ:=[399300]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state23:Coords:=eval% (snapshot widths23 (unpack state22))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump23:blockJumps widths23 (unpack state22)=some (unpack state23):=by decide +kernel
private def widths24:List ℕ:=[439230]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state24:Coords:=eval% (snapshot widths24 (unpack state23))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump24:blockJumps widths24 (unpack state23)=some (unpack state24):=by decide +kernel
private def widths25:List ℕ:=[168470]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state25:Coords:=eval% (snapshot widths25 (unpack state24))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump25:blockJumps widths25 (unpack state24)=some (unpack state25):=by decide +kernel
private def widths26:List ℕ:=[500000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state26:Coords:=eval% (snapshot widths26 (unpack state25))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump26:blockJumps widths26 (unpack state25)=some (unpack state26):=by decide +kernel
private def widths27:List ℕ:=[550000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state27:Coords:=eval% (snapshot widths27 (unpack state26))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump27:blockJumps widths27 (unpack state26)=some (unpack state27):=by decide +kernel
private def widths28:List ℕ:=[605000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state28:Coords:=eval% (snapshot widths28 (unpack state27))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump28:blockJumps widths28 (unpack state27)=some (unpack state28):=by decide +kernel
private def widths29:List ℕ:=[665500]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state29:Coords:=eval% (snapshot widths29 (unpack state28))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump29:blockJumps widths29 (unpack state28)=some (unpack state29):=by decide +kernel
private def widths30:List ℕ:=[732050]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state30:Coords:=eval% (snapshot widths30 (unpack state29))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump30:blockJumps widths30 (unpack state29)=some (unpack state30):=by decide +kernel
private def widths31:List ℕ:=[805255]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state31:Coords:=eval% (snapshot widths31 (unpack state30))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump31:blockJumps widths31 (unpack state30)=some (unpack state31):=by decide +kernel
private def widths32:List ℕ:=[885780]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state32:Coords:=eval% (snapshot widths32 (unpack state31))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump32:blockJumps widths32 (unpack state31)=some (unpack state32):=by decide +kernel
private def widths33:List ℕ:=[256415]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state33:Coords:=eval% (snapshot widths33 (unpack state32))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump33:blockJumps widths33 (unpack state32)=some (unpack state33):=by decide +kernel
private def widths34:List ℕ:=[1000000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state34:Coords:=eval% (snapshot widths34 (unpack state33))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump34:blockJumps widths34 (unpack state33)=some (unpack state34):=by decide +kernel
private def widths35:List ℕ:=[1000000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state35:Coords:=eval% (snapshot widths35 (unpack state34))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump35:blockJumps widths35 (unpack state34)=some (unpack state35):=by decide +kernel
private def widths36:List ℕ:=[1200000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state36:Coords:=eval% (snapshot widths36 (unpack state35))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump36:blockJumps widths36 (unpack state35)=some (unpack state36):=by decide +kernel
private def widths37:List ℕ:=[1320000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state37:Coords:=eval% (snapshot widths37 (unpack state36))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump37:blockJumps widths37 (unpack state36)=some (unpack state37):=by decide +kernel
private def widths38:List ℕ:=[1452000]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state38:Coords:=eval% (snapshot widths38 (unpack state37))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump38:blockJumps widths38 (unpack state37)=some (unpack state38):=by decide +kernel
private def widths39:List ℕ:=[1597200]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state39:Coords:=eval% (snapshot widths39 (unpack state38))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump39:blockJumps widths39 (unpack state38)=some (unpack state39):=by decide +kernel
private def widths40:List ℕ:=[1756920]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state40:Coords:=eval% (snapshot widths40 (unpack state39))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump40:blockJumps widths40 (unpack state39)=some (unpack state40):=by decide +kernel
private def widths41:List ℕ:=[673880]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private def state41:Coords:=eval% (snapshot widths41 (unpack state40))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem jump41:blockJumps widths41 (unpack state40)=some (unpack state41):=by decide +kernel
private theorem journey:blockJumps (widths0++(widths1++(widths2++(widths3++(widths4++(widths5++(widths6++(widths7++(widths8++(widths9++(widths10++(widths11++(widths12++(widths13++(widths14++(widths15++(widths16++(widths17++(widths18++(widths19++(widths20++(widths21++(widths22++(widths23++(widths24++(widths25++(widths26++(widths27++(widths28++(widths29++(widths30++(widths31++(widths32++(widths33++(widths34++(widths35++(widths36++(widths37++(widths38++(widths39++(widths40++(widths41)))))))))))))))))))))))))))))))))))))))))) initialCell174=some (unpack state41):=by
  rw [continue_jumps jump0,continue_jumps jump1,continue_jumps jump2,continue_jumps jump3,continue_jumps jump4,continue_jumps jump5,continue_jumps jump6,continue_jumps jump7,continue_jumps jump8,continue_jumps jump9,continue_jumps jump10,continue_jumps jump11,continue_jumps jump12,continue_jumps jump13,continue_jumps jump14,continue_jumps jump15,continue_jumps jump16,continue_jumps jump17,continue_jumps jump18,continue_jumps jump19,continue_jumps jump20,continue_jumps jump21,continue_jumps jump22,continue_jumps jump23,continue_jumps jump24,continue_jumps jump25,continue_jumps jump26,continue_jumps jump27,continue_jumps jump28,continue_jumps jump29,continue_jumps jump30,continue_jumps jump31,continue_jumps jump32,continue_jumps jump33,continue_jumps jump34,continue_jumps jump35,continue_jumps jump36,continue_jumps jump37,continue_jumps jump38,continue_jumps jump39,continue_jumps jump40]
  exact jump41
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1500000000 in
private theorem finish:containsAddress (unpack state41) 22865466=true:=by decide +kernel
private theorem checkedJourney:blockPrefix (widths0++(widths1++(widths2++(widths3++(widths4++(widths5++(widths6++(widths7++(widths8++(widths9++(widths10++(widths11++(widths12++(widths13++(widths14++(widths15++(widths16++(widths17++(widths18++(widths19++(widths20++(widths21++(widths22++(widths23++(widths24++(widths25++(widths26++(widths27++(widths28++(widths29++(widths30++(widths31++(widths32++(widths33++(widths34++(widths35++(widths36++(widths37++(widths38++(widths39++(widths40++(widths41)))))))))))))))))))))))))))))))))))))))))) 22865466=true:=from_journey (widths0++(widths1++(widths2++(widths3++(widths4++(widths5++(widths6++(widths7++(widths8++(widths9++(widths10++(widths11++(widths12++(widths13++(widths14++(widths15++(widths16++(widths17++(widths18++(widths19++(widths20++(widths21++(widths22++(widths23++(widths24++(widths25++(widths26++(widths27++(widths28++(widths29++(widths30++(widths31++(widths32++(widths33++(widths34++(widths35++(widths36++(widths37++(widths38++(widths39++(widths40++(widths41)))))))))))))))))))))))))))))))))))))))))) 22865466 (unpack state41) journey finish
end MinkowskiSeparation.CenterGrowth
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1.H2:=packed_census (ds:=widths0++(widths1++(widths2++(widths3++(widths4++(widths5++(widths6++(widths7++(widths8++(widths9++(widths10++(widths11++(widths12++(widths13++(widths14++(widths15++(widths16++(widths17++(widths18++(widths19++(widths20++(widths21++(widths22++(widths23++(widths24++(widths25++(widths26++(widths27++(widths28++(widths29++(widths30++(widths31++(widths32++(widths33++(widths34++(widths35++(widths36++(widths37++(widths38++(widths39++(widths40++(widths41)))))))))))))))))))))))))))))))))))))))))) (H:=22865466) checkedJourney (by decide)
