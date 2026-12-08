import OMAReductions.R_oeis_a048820_R1_H3_R17_H2_R1
open private OMA.R_oeis_a048820_R1.branch_value OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1

/-! Forbidden digit words at a fixed contact imply bounded runs, and Farey separation gives a uniform lower bound for rational approximation. The crossing parametrization is due to @julianibarz. Credit: @Oceanswave. -/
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

theorem coarsest {a b : ℝ} (ha : 0<a) (hb : b<1) (ab : a<b) :
    ∃ m k : ℕ, k%2=1 ∧ (k:ℝ)-1≤2^m*a ∧ 2^m*a<k ∧ (k:ℝ)<2^m*b ∧ 2^m*b≤k+1 := by
  classical
  let P (n : ℕ) := ∃ k : ℕ, (2:ℝ)^n*a<k ∧ (k:ℝ)<2^n*b
  have ex : ∃ n : ℕ,P n := by
    obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (2/(b-a)) (show (1:ℝ)<2 by norm_num)
    have span:=(div_lt_iff₀ (sub_pos.mpr ab)).mp h
    have nn : 0≤(2:ℝ)^n*a := by positivity
    refine ⟨n,⌊(2:ℝ)^n*a⌋₊+1,?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((2:ℝ)^n*a)
    · push_cast
      linarith [Nat.floor_le nn]
  have nonzero : Nat.find ex≠0 := by
    intro z
    obtain ⟨k,h₁,h₂⟩ := z ▸ Nat.find_spec ex
    simp only [pow_zero,one_mul] at h₁ h₂
    have lo : (0:ℝ)<k := lt_trans ha h₁
    have hi : (k:ℝ)<1 := lt_trans h₂ hb
    have lo' : 0<k := by exact_mod_cast lo
    have hi' : k<1 := by exact_mod_cast hi
    omega
  let u:=Nat.find ex-1
  have suc : u+1=Nat.find ex := by dsimp [u];omega
  have prev : ¬P u := Nat.find_min ex (by omega)
  obtain ⟨k,kl,kr⟩:=Nat.find_spec ex
  rw [←suc,pow_succ] at kl kr
  have odd : k%2=1 := by
    by_contra! h
    have same : 2*(k/2)=k := by omega
    have eq : (2:ℝ)*(k/2:ℕ)=k := by exact_mod_cast same
    apply prev
    exact ⟨k/2,by linarith,by linarith⟩
  have natEq : 2*(k/2)+1=k := by omega
  have eq : (2:ℝ)*(k/2:ℕ)+1=k := by exact_mod_cast natEq
  refine ⟨u+1,k,odd,?_,?_,?_,?_⟩ <;> rw [pow_succ]
  · by_contra! fail
    exact prev ⟨k/2,by linarith,by linarith⟩
  · exact kl
  · exact kr
  · by_contra! fail
    apply prev
    refine ⟨k/2+1,?_,?_⟩ <;> push_cast <;> linarith

theorem trapped {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : 0<a) (hb : b<1) (ab : a<b) (fa : f a=a) (fb : f b=b) :
    ∃ m k : ℕ, k%2=1 ∧ a<(k:ℝ)/2^m ∧ (k:ℝ)/2^m<b ∧
      ∀ i : ℕ, |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|≤1/2^m := by
  obtain ⟨m,k,odd,bl,kl,kr,br⟩:=coarsest ha hb ab
  have pos : (0:ℝ)<2^m := by positivity
  have ar : a<(k:ℝ)/2^m := (lt_div_iff₀ pos).mpr (by linarith)
  have rb : (k:ℝ)/2^m<b := (div_lt_iff₀ pos).mpr (by linarith)
  have maps : MapsTo f (Icc a b) (Icc a b) := by
    intro x hx
    have inside_ : Icc a b ⊆ Icc (0:ℝ) 1 := fun _ he=>⟨ha.le.trans he.1,he.2.trans hb.le⟩
    have left:=increasing hf (inside_ ⟨le_rfl,ab.le⟩) (inside_ hx) hx.1
    have right:=increasing hf (inside_ hx) (inside_ ⟨ab.le,le_rfl⟩) hx.2
    exact ⟨fa ▸ left,fb ▸ right⟩
  refine ⟨m,k,odd,ar,rb,fun i=>?_⟩
  have inside_:=maps.iterate i (show (k:ℝ)/2^m∈Icc a b from ⟨ar.le,rb.le⟩)
  obtain ⟨lo,hi⟩:=inside_
  have lower : ((k:ℝ)-1)/2^m≤a := (div_le_iff₀ pos).mpr (by linarith)
  have upper : b≤((k:ℝ)+1)/2^m := (le_div_iff₀ pos).mpr (by linarith)
  rw [sub_div] at lower
  rw [add_div] at upper
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh.Orbit

namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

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

private theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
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

theorem no_dyadic_fixed {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (two : 2 ≤ m)
    (odd : k%2=1) (lim : k≤2^m) : f ((k:ℝ)/2^m)≠(k:ℝ)/2^m := by
  intro fixed
  have den : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one den).mpr (by exact_mod_cast lim)⟩
  have eq:=dyadic_fiber hf mem m k fixed
  have vp : (0:ℝ)<(vertex m k).2 := by exact_mod_cast positive m k
  have cross:= (div_eq_div_iff den.ne' vp.ne').mp eq
  have integral : k*(vertex m k).2=(vertex m k).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (by exact Nat.odd_iff.mpr odd)).pow_left m
  have dvd : 2^m∣k*(vertex m k).2 := integral ▸ dvd_mul_left _ _
  have lead := Nat.le_of_dvd (positive m k) (cop.dvd_of_dvd_mul_left dvd)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le two
  have hi:=small_denom n k (by simpa only [Nat.add_comm n 2] using lim)
  rw [Nat.add_comm n 2] at hi
  omega
end MinkowskiLocalSlopes.Mesh.Orbit

namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem no_left_dyadic {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (m k : ℕ) : x≠(k:ℝ)/2^m := by
  induction m generalizing k with
  | zero=>
    intro h
    have eq : x=(k:ℝ):=by simpa using h
    have a : (0:ℝ)<k:=eq ▸ hx.1
    have b : (k:ℝ)<1:=by linarith [hx.2]
    have a' : 0<k:=by exact_mod_cast a
    have b' : k<1:=by exact_mod_cast b
    omega
  | succ m ih=>
    intro h
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · apply ih (k/2)
      have twice : k=2*(k/2):=by omega
      have cast : (k:ℝ)=2*(k/2:ℕ):=by exact_mod_cast twice
      rw [h,cast,pow_succ]
      field_simp
    · have lim : k≤2^(m+1) := by
        have less : (k:ℝ)/2^(m+1)<1 := h ▸ (show x<1 by linarith [hx.2])
        exact_mod_cast ((div_lt_one (by positivity)).mp less).le
      have two : 2 ≤ m+1 := by
        by_contra! bad
        have z : m=0:=by omega
        rw [z] at h
        norm_num at h
        have low : (0:ℝ)<k:=by linarith [hx.1]
        have high : (k:ℝ)<1:=by linarith [hx.2]
        have low' : 0<k:=by exact_mod_cast low
        have high' : k<1:=by exact_mod_cast high
        omega
      exact no_dyadic_fixed hf two odd lim (h ▸ fx)

end MinkowskiLocalSlopes.Mesh.Orbit

namespace MinkowskiSeparation
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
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

end MinkowskiSeparation

namespace MinkowskiSeparation.MixedGrowth
noncomputable def address (y:ℝ) (n:ℕ):ℕ:=⌊(2:ℝ)^n*y⌋₊
noncomputable def bit (y:ℝ) (n:ℕ):Bool:=decide (address y (n+1)≠2*address y n)

theorem cell_address {y:ℝ} (yp:0≤y) (n:ℕ):
    (address y n:ℝ)≤(2:ℝ)^n*y ∧ (2:ℝ)^n*y<(address y n:ℝ)+1:=
  ⟨Nat.floor_le (mul_nonneg (by positivity) yp),Nat.lt_floor_add_one _⟩

theorem address_succ {y:ℝ} (yp:0≤y) (n:ℕ):
    address y (n+1)=2*address y n+(if bit y n then 1 else 0):=by
  obtain ⟨l,r⟩:=cell_address yp n
  obtain ⟨a,b⟩:=cell_address yp (n+1)
  rw [pow_succ] at a b
  have lo:2*(address y n:ℝ)<(address y (n+1):ℝ)+1:=by linarith only [l,b]
  have hi:(address y (n+1):ℝ)<2*((address y n:ℝ)+1):=by linarith only [a,r]
  have x:2*address y n<address y (n+1)+1:=by exact_mod_cast lo
  have z:address y (n+1)<2*(address y n+1):=by exact_mod_cast hi
  unfold bit;split <;> simp only [decide_eq_true_eq,ne_eq,not_not] at * <;> omega

def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n

end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology

theorem nondyadic_reflect {x:ℝ} (xp:0≤x) (nd:Nondyadic x):Nondyadic (1-x):=by
  intro n j eq
  have P:0 < (2:ℝ)^n:=by positivity
  have id:=(eq_div_iff P.ne').mp eq
  have fit:j≤2^n:=by exact_mod_cast (by nlinarith only [id,mul_nonneg xp P.le] : (j:ℝ)≤2^n)
  apply nd n (2^n-j)
  rw [Nat.cast_sub fit,Nat.cast_pow,Nat.cast_ofNat]
  apply (eq_div_iff P.ne').mpr
  linarith only [id]

theorem reflected_address {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (nd:Nondyadic x) (n:ℕ):
    address x n+address (1-x) n+1=2^n:=by
  let M:ℝ:=2^n
  have pos:0 < M:=by dsimp [M];positivity
  obtain ⟨a,b⟩:=cell_address unit.1 n
  obtain ⟨c,d⟩:=cell_address (sub_nonneg.mpr unit.2) n
  have strict:(address x n:ℝ) < (2:ℝ)^n*x:=a.lt_of_ne (by
    intro eq;apply nd n (address x n);apply (eq_div_iff pos.ne').mpr;rw [mul_comm,←eq])
  have lo:address x n+address (1-x) n < 2^n:=by
    exact_mod_cast (by linarith only [strict,c] : (address x n:ℝ)+address (1-x) n < (2:ℝ)^n)
  have hi:2^n < address x n+address (1-x) n+2:=by
    exact_mod_cast (by linarith only [b,d] : (2:ℝ)^n < (address x n:ℝ)+address (1-x) n+2)
  omega

theorem reflected_bit {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (nd:Nondyadic x) (n:ℕ):
    bit (1-x) n=(!bit x n):=by
  have cur:=reflected_address unit nd n
  have nxt:=reflected_address unit nd (n+1)
  rw [address_succ unit.1,address_succ (sub_nonneg.mpr unit.2),pow_succ] at nxt
  cases a:bit x n <;> cases b:bit (1-x) n <;> simp_all <;> omega

theorem reflected_maximum {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (wide:x∈Icc (1/4:ℝ) (3/4)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    IsLocalMax (fun t=>f t-t) (1-x):=by
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-x≤f v-v}∈𝓝 x from valley)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min δ (1/4),lt_min dp (by norm_num),?_⟩
  intro y near
  rw [Real.dist_eq] at near
  have yb:|y-(1-x)| < 1/4:=near.trans_le (min_le_right ..)
  obtain ⟨lo,hi⟩:=abs_lt.mp yb
  have yu:1-y∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  have h:=ball (show 1-y∈Metric.ball x δ by
    rw [Metric.mem_ball,Real.dist_eq,show 1-y-x= -(y-(1-x)) by ring,abs_neg]
    exact near.trans_le (min_le_left ..))
  change f x-x≤f (1-y)-(1-y) at h
  have H:=hf.2.2.2.1 (1-y) yu
  rw [show 1-(1-y)=y by ring] at H
  change f y-y≤f (1-x)-(1-x)
  rw [hf.2.2.2.1 x unit,fx]
  linarith only [h,H,fx]

end MinkowskiSeparation.MixedGrowth

namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def weights : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (1,0) else (0,1)
  | n+1,j=>if j%2=0 then weights n (j/2) else add (weights n (j/2)) (weights n (j/2+1))

def combine (P Q w:Frac):Frac:=(w.1*P.1+w.2*Q.1,w.1*P.2+w.2*Q.2)

theorem vertex_coordinates (m i N j:ℕ) (fit:j≤2^N):vertex (m+N) (2^N*i+j)=
    combine (vertex m i) (vertex m (i+1)) (weights N j):=by
  induction N generalizing j with
  | zero=>
    have e:j=0 ∨ j=1:=by simpa using (Nat.le_one_iff_eq_zero_or_eq_one.mp fit)
    rcases e with rfl|rfl <;> simp [weights,combine]
  | succ n ih=>
    let k:=j/2
    have lim:j≤2^n*2:=by simpa only [pow_succ] using fit
    have le:k≤2^n:=by dsimp [k];omega
    have adv:2^(n+1)*i=2*(2^n*i):=by ring
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have ix:j=2*k:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k) by omega,even_vertex,ih _ le]
      simp only [weights,if_pos even,k]
    · have ix:j=2*k+1:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k)+1 by omega,odd_vertex,
        show 2^n*i+k+1=2^n*i+(k+1) by omega,ih _ le,ih _ (by omega)]
      simp only [weights,if_neg (show j%2≠0 by omega),k,combine,add,Nat.add_mul]
      congr 1 <;> omega

def det (p q:Frac):ℤ:=(p.1:ℤ)*q.2-(p.2:ℤ)*q.1

theorem cross_displacement (P Q L R:Frac) (unit:P.2*Q.1=P.1*Q.2+1):
    ((combine P Q L).2:ℤ)*(combine P Q R).1-((combine P Q L).1:ℤ)*(combine P Q R).2=det L R:=by
  have eq:(P.2:ℤ)*Q.1=P.1*Q.2+1:=by exact_mod_cast unit
  simp only [combine,det,Nat.cast_add,Nat.cast_mul]
  linear_combination ((L.1:ℤ)*R.2-L.2*R.1)*eq

theorem point_coordinates {m i N l j:ℕ} (fit:i < 2^m) (hl:l≤2^N) (hj:j≤2^N):
    let U:=2^N*i; let a:=vertex (m+N) (U+l); let b:=vertex (m+N) (U+j)
    (point (m+N) (U+j)-point (m+N) (U+l))*(a.2*b.2:ℝ)=(det (weights N l) (weights N j):ℝ):=by
  dsimp only
  let a:=vertex (m+N) (2^N*i+l)
  let b:=vertex (m+N) (2^N*i+j)
  have ap:0 < (a.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+l)
  have bp:0 < (b.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+j)
  have h:=cross_displacement (vertex m i) (vertex m (i+1)) (weights N l) (weights N j) (oriented m i fit)
  rw [←vertex_coordinates _ _ _ _ hl,←vertex_coordinates _ _ _ _ hj] at h
  have hr:(a.2:ℝ)*b.1-(a.1:ℝ)*b.2=(det (weights N l) (weights N j):ℝ):=by exact_mod_cast h
  change ((b.1:ℝ)/b.2-(a.1:ℝ)/a.2)*(a.2*b.2)=_
  calc _=(a.2:ℝ)*b.1-(a.1:ℝ)*b.2:=by field_simp
       _ = _:=hr

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def above (N l j k:ℕ):Prop:=
  let L:=weights N l; let J:=weights N j; let R:=weights N k
  let a:=((j:ℤ)+1-l)*det L R; let b:=((k:ℤ)-l)*det L J
  l < j ∧ j < k ∧ k≤2^N ∧ 0 < det L J ∧ 0 < det J R ∧
    a*J.1 < b*R.1 ∧ a*J.2 ≤ b*R.2

instance (N l j k:ℕ):Decidable (above N l j k):=by unfold above;infer_instance

theorem chord_slope {m i N l j k:ℕ} (fit:i < 2^m) (check_:above N l j k):
    let P:=fun v=>point (m+N) (2^N*i+v)
    P l < P j ∧ P j < P k ∧ ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l):=by
  obtain ⟨lj,jk,limit,dl,dj,left_,right_⟩:=check_
  let U:=2^N*i
  let P:=fun v=>point (m+N) (U+v)
  let D:=fun v:ℕ=>((vertex (m+N) (U+v)).2:ℝ)
  let L:=weights N l;let J:=weights N j;let R:=weights N k
  let A:ℝ:=((j:ℝ)+1-l)*det L R;let B:ℝ:=((k:ℝ)-l)*det L J
  have leftR:A*J.1 < B*R.1:=by dsimp [A,B,L,J,R];exact_mod_cast left_
  have rightR:A*J.2≤B*R.2:=by dsimp [A,B,L,J,R];exact_mod_cast right_
  let p:=vertex m i;let q:=vertex m (i+1)
  have weights_ (v:ℕ) (hv:v≤2^N):D v=(weights N v).1*p.2+(weights N v).2*q.2:=by
    dsimp [D,U,p,q];rw [vertex_coordinates _ _ _ _ hv];simp [combine]
  have strict:A*D j < B*D k:=by
    rw [weights_ j (by omega),weights_ k limit]
    have g:=mul_lt_mul_of_pos_right leftR (show 0 < (p.2:ℝ) by exact_mod_cast positive m i)
    have h:=mul_le_mul_of_nonneg_right rightR (show 0≤(q.2:ℝ) by positivity)
    change A*(J.1*p.2+J.2*q.2) < B*(R.1*p.2+R.2*q.2)
    linarith only [g,h]
  have denpos (v:ℕ):0 < D v:=by dsimp [D];exact_mod_cast positive (m+N) (U+v)
  have w (a b:ℕ) (ha:a≤2^N) (hb:b≤2^N):
      (P b-P a)*(D a*D b)=(det (weights N a) (weights N b):ℝ):=point_coordinates fit ha hb
  have W:=w l j (by omega) (by omega)
  have V:=w l k (by omega) limit
  have E:=w j k (by omega) limit
  have grow {a b:ℕ} (h:0 < (P b-P a)*(D a*D b)):P a < P b:=
    sub_pos.mp ((mul_pos_iff_of_pos_right (mul_pos (denpos _) (denpos _))).mp h)
  refine ⟨grow (W ▸ (by exact_mod_cast dl)),grow (E ▸ (by exact_mod_cast dj)),?_⟩
  change ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l)
  change (((j:ℝ)+1-l)*_) *D j < (((k:ℝ)-l)*_)*D k at strict
  change _=(det L J:ℝ) at W;change _=(det L R:ℝ) at V
  rw [←V,←W] at strict
  apply (mul_lt_mul_iff_left₀ (mul_pos (mul_pos (denpos l) (denpos j)) (denpos k))).mp
  linarith only [strict]

theorem chord_excludes {a b c L J K M z:ℝ} (ab:a < b) (bc:b < c)
    (left_:z+L≤M*a) (right_:z+K≤M*c) (upper:M*b < z+J+1)
    (slope:(J+1-L)*(c-a) < (K-L)*(b-a)):False:=by
  have h:=mul_le_mul_of_nonneg_right left_ (sub_nonneg.mpr bc.le)
  have g:=mul_le_mul_of_nonneg_right right_ (sub_nonneg.mpr ab.le)
  have v:=mul_lt_mul_of_pos_right upper (sub_pos.mpr (ab.trans bc))
  linarith only [h,g,v,slope]

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords

def block (s:ℕ→Bool) (m:ℕ):ℕ→ℕ
  | 0=>0
  | t+1=>2*block s m t+if s (m+t) then 1 else 0

theorem block_lt (s:ℕ→Bool) (m n:ℕ):block s m n < 2^n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [block,pow_succ];split <;> omega

theorem block_append (s:ℕ→Bool) (m n h:ℕ):
    block s m (n+h)=2^h*block s m n+block s (m+n) h:=by
  induction h with
  | zero=>simp [block]
  | succ h ih=>
    rw [←Nat.add_assoc,block,block.eq_2 s (m+n),ih,pow_succ,←Nat.add_assoc]
    ring

theorem block_address {x:ℝ} (xp:0≤x) (m n:ℕ):
    address x (m+n)=2^n*address x m+block (bit x) m n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [←Nat.add_assoc,address_succ xp,block,ih,pow_succ];ring

theorem block_prefix_bounds {s:ℕ→Bool} {m n h j:ℕ} (prefix_:block s m n=j):
    2^h*j≤block s m (n+h) ∧ block s m (n+h) < 2^h*(j+1):=by
  rw [block_append,prefix_,Nat.mul_succ]
  have sz:=block_lt s (m+n) h
  omega

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded0 : ∀ j:Fin 8,above 6 31 (32+j.val) 47:=by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded1 : ∀ j:Fin 16,above 7 0 (32+j.val) 59:=by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded2 : ∀ j:Fin 256,above 12 0 (1536+j.val) 1915:=by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded3 : ∀ j:Fin 16,above 11 1007 (1008+j.val) 1503:=by decide +kernel
end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set
open scoped Topology

theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]

theorem fixed_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n;i < 2^n ∧ point n i≤x ∧ x≤point n (i+1):=by
  obtain ⟨i,sz,lo,hi,L,R⟩:=locate hf ⟨unit.1,unit.2.le⟩ n
  rw [fx] at L R
  have strict:(2:ℝ)^n*x < (i:ℝ)+1:=R.lt_of_ne (by
    intro eq;apply nd n (i+1);apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq)
  have idx:address x n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) unit.1)).mpr ⟨L,strict⟩
  rw [idx];exact ⟨sz,lo,hi⟩

theorem supporting_blocks {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,∀ N l k:ℕ,¬above N l (block (bit x) m N) k:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v≤f x-x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late N l k test
  let i:=address x m
  let U:=2^N*i
  let j:=block (bit x) m N
  let M:ℝ:=2^(m+N)
  let P:=fun v=>point (m+N) (U+v)
  obtain ⟨fit,A,B⟩:=fixed_cell hf unit fx nd m
  change i < 2^m at fit
  change point m i≤x at A;change x≤point m (i+1) at B
  have w:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have s:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ)≤ m:=by exact_mod_cast late
    nlinarith only [s,mul_le_mul_of_nonneg_right tm dp.le,dp])
  have UB:U+2^N≤2^(m+N):=by
    rw [pow_add,mul_comm (2^m)]
    dsimp [U];rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ fit
  have endpoints (v:ℕ) (sz:v≤2^N):(U:ℝ)+v≤M*P v:=by
    have left:=point_order (n:=m+N) (show U≤U+v by omega) (by omega)
    have right_:=point_order (n:=m+N) (show U+v≤U+2^N by omega) UB
    rw [show U+2^N=2^N*(i+1) by dsimp [U];ring,MinkowskiLocalSlopes.Mesh.Orbit.inherited] at right_
    change point (m+N) (2^N*i)≤P v at left
    rw [MinkowskiLocalSlopes.Mesh.Orbit.inherited] at left
    change P v≤point m (i+1) at right_
    have ev:=ball (show P v∈Metric.ball x δ by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [A,B,left,right_,w,small])
    change f (P v)-P v≤f x-x at ev
    have fixedV:= (mesh_value hf (n:=m+N) (i:=U+v) (by omega)).2
    change f (P v)=((U+v:ℕ):ℝ)/M at fixedV
    rw [fx,fixedV] at ev
    have mp:0 < M:=by dsimp [M];positivity
    have z:((U+v:ℕ):ℝ)/M≤P v:=by linarith
    simpa only [Nat.cast_add,mul_comm] using (div_le_iff₀ mp).mp z
  have idx:address x (m+N)=U+j:=block_address unit.1 m N
  obtain ⟨_,F,_⟩:=fixed_cell hf unit fx nd (m+N)
  have dy:=(cell_address unit.1 (m+N)).2
  rw [idx] at F dy
  change P j≤x at F
  have u:M*P j < (U:ℝ)+j+1:=(mul_le_mul_of_nonneg_left F (show 0≤M by dsimp [M];positivity)).trans_lt
    (by simpa only [Nat.cast_add] using dy)
  obtain ⟨ab,bc,ch⟩:=chord_slope fit test
  exact chord_excludes ab bc (endpoints l (by exact test.1.le.trans (test.2.1.le.trans test.2.2.1)))
    (endpoints k test.2.2.1) u ch

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def contactWords (s:ℕ→Bool):Prop:=∃ T:ℕ,∀ m≥T,
    block s m 3≠4 ∧ block s m 3≠2 ∧ block s m 4≠6 ∧ block s m 7≠63

theorem exclude_short {s:ℕ→Bool} {m k h q l r:ℕ}
    (cert:∀ a:Fin (2^h),above (k+h) l (2^h*q+a.val) r)
    (free_:∀ N l r:ℕ,¬above N l (block s m N) r):block s m k≠q:=by
  intro eq
  have chosen:=cert ⟨block s (m+k) h,block_lt ..⟩
  apply free_ (k+h) l r
  simpa only [block_append,eq] using chosen

theorem max_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    contactWords (bit x):=by
  obtain ⟨T,all_⟩:=supporting_blocks hf unit fx nd peak
  refine ⟨T,fun m late=>?_⟩
  have free_:=all_ m late
  exact ⟨exclude_short (h:=3) excluded0 free_,exclude_short (h:=4) excluded1 free_,
    exclude_short (h:=8) excluded2 free_,exclude_short (h:=4) excluded3 free_⟩

theorem min_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    contactWords (fun n=> !bit x n):=by
  have l:=win.1;have r:=win.2
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith,by linarith⟩
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith,by linarith⟩
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have id:(fun n=> !bit x n)=bit (1-x):=funext (fun n=>(reflected_bit dom nd n).symm)
  rw [id]
  exact max_forbidden hf ⟨by linarith [dom.2],by linarith [half.1]⟩ (by rw [hf.2.2.2.1 x dom,fx])
    (nondyadic_reflect dom.1 nd) (reflected_maximum hf wide fx valley)

end MinkowskiSeparation.MixedGrowth.Chords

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

namespace MinkowskiSeparation.Shadow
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
end MinkowskiSeparation.Shadow

namespace MinkowskiSeparation.Bisection
def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)

theorem one_gap {s:Box} {x:ℝ} {p q L:ℕ} (qp:0<q) (det:s.b*s.c=s.a*s.d+1)
    (cap:q < min s.b s.d) (boundB:s.b ≤ L) (boundD:s.d ≤ L) (h:insideFarey s x) :
    1 ≤ (L:ℝ)*q*|x-(p:ℝ)/q|:=by
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have qpR:(p:ℝ)/q*q=p:=div_mul_cancel₀ _ qr.ne'
  have first:¬(s.a*q ≤ s.b*p ∧ p*s.d ≤ s.c*q):=by
    rintro ⟨l,r⟩
    exact (not_le_of_gt cap) (Shadow.closed_den det qp l r)
  have gap {v:ℕ} (bound:v ≤ L) (one:1 ≤ (v:ℝ)*q*|x-(p:ℝ)/q|) :
      1 ≤ (L:ℝ)*q*|x-(p:ℝ)/q|:=by
    apply one.trans
    gcongr
  by_cases low:s.b*p < s.a*q
  · apply gap boundB
    have delta:(s.b:ℝ)*p+1 ≤ (s.a:ℝ)*q:=by exact_mod_cast (show s.b*p+1 ≤ s.a*q from low)
    have mx:=mul_le_mul_of_nonneg_right h.1 qr.le
    have ab:=mul_le_mul_of_nonneg_left (le_abs_self (x-(p:ℝ)/q)) (show 0 ≤ (s.b:ℝ)*q by positivity)
    nlinarith only [delta,mx,ab,congrArg (fun z:ℝ=>z*s.b) qpR]
  · apply gap boundD
    have high:s.c*q<p*s.d:=lt_of_not_ge (fun k=>first ⟨le_of_not_gt low,k⟩)
    have delta:(s.c:ℝ)*q+1 ≤ (p:ℝ)*s.d:=by exact_mod_cast (show s.c*q+1 ≤ p*s.d from high)
    have mx:=mul_le_mul_of_nonneg_right h.2 qr.le
    have ab:=mul_le_mul_of_nonneg_left (neg_le_abs (x-(p:ℝ)/q)) (show 0 ≤ (s.d:ℝ)*q by positivity)
    nlinarith only [delta,mx,ab,congrArg (fun z:ℝ=>z*s.d) qpR]
end MinkowskiSeparation.Bisection

namespace MinkowskiSeparation.MixedGrowth
def pair (bits:ℕ→Bool):ℕ→ℕ×ℕ
  | 0=>(1,1)
  | n+1=>let p:=pair bits n
         if bits n then (p.1+p.2,p.2) else (p.1,p.1+p.2)

def height (bits:ℕ→Bool) (n:ℕ):=min (pair bits n).1 (pair bits n).2

theorem grow_coordinates (bits:ℕ→Bool):Monotone (fun n=>(pair bits n).1) ∧ Monotone (fun n=>(pair bits n).2):=by
  constructor <;> apply monotone_nat_of_le_succ <;> intro n <;> rw [pair] <;> split <;> simp

theorem height_mono (bits:ℕ→Bool):Monotone (height bits):=by
  obtain ⟨a,b⟩:=grow_coordinates bits
  intro x y le;exact min_le_min (a le) (b le)

theorem sum_growth (bits:ℕ→Bool) (n t:ℕ):
    (pair bits n).1+(pair bits n).2+t*height bits n≤(pair bits (n+t)).1+(pair bits (n+t)).2:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have low:=height_mono bits (show n≤n+t by omega)
    have a:=low.trans (min_le_left (pair bits (n+t)).1 (pair bits (n+t)).2)
    have b:=low.trans (min_le_right (pair bits (n+t)).1 (pair bits (n+t)).2)
    rw [←Nat.add_assoc,pair.eq_2,Nat.succ_mul]
    split <;> dsimp only <;> omega

def Mixed (bits:ℕ→Bool) (a b:ℕ):Prop:=∀ dir:Bool,∃ j:ℕ,a≤j ∧ j<b ∧ bits j=dir

theorem mixed_height {bits:ℕ→Bool} {a b:ℕ} (both:Mixed bits a b):
    max (pair bits a).1 (pair bits a).2 ≤ height bits b:=by
  obtain ⟨j,hj,jb,r⟩:=both true
  obtain ⟨k,hk,kb,l⟩:=both false
  obtain ⟨am,bm⟩:=grow_coordinates bits
  have aj:=am hj;have bj:=bm hj
  have ak:=am hk;have bk:=bm hk
  have ej:=am (show j+1≤b by omega)
  have ek:=bm (show k+1≤b by omega)
  change (pair bits (j+1)).1 ≤ (pair bits b).1 at ej
  change (pair bits (k+1)).2 ≤ (pair bits b).2 at ek
  rw [pair,if_pos r] at ej
  rw [pair,if_neg (by simp [l])] at ek
  dsimp only at *
  unfold height;omega
def sideIndex (i:ℕ) (side:Bool):ℕ:=if side then i+1 else i

theorem constant_word {y:ℝ} (yp:0≤y) (side:Bool) (n t:ℕ)
    (h:∀ j<t,bit y (n+j)=side):
    sideIndex (address y (n+t)) side=2^t*sideIndex (address y n) side:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have rec_:=address_succ yp (n+t)
    rw [h t (by omega)] at rec_
    have old:=ih (fun j less=>h j (by omega))
    rw [←Nat.add_assoc,rec_,pow_succ]
    cases side <;> simp only [sideIndex,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at * <;> nlinarith only [old]

theorem near_edge {y:ℝ} (yp:0≤y) (n:ℕ) (side:Bool):
    |y-(sideIndex (address y n) side:ℝ)/2^n| ≤ 1/(2:ℝ)^n:=by
  have pp:0<(2:ℝ)^n:=by positivity
  have abs_(u:ℝ):|u*2^n|=|u| *(2:ℝ)^n:=by rw [abs_mul,abs_of_pos pp]
  rw [←mul_le_mul_iff_of_pos_right pp,←abs_,div_mul_cancel₀ _ pp.ne',
    sub_mul,div_mul_cancel₀ _ pp.ne',abs_le]
  obtain ⟨l,r⟩:=cell_address yp n
  cases side <;> simp only [sideIndex,Bool.false_eq_true,if_true,if_false,Nat.cast_add,Nat.cast_one] <;>
    constructor <;> linarith only [l,r]
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set

theorem pair_address {y:ℝ} (yp:0≤y) (yu:y<1) (n:ℕ):
    pair (bit y) n=((mesh n (address y n)).b,(mesh n (address y n)).d):=by
  induction n with
  | zero=>
    have zero:address y 0=0:=by
      unfold address;rw [pow_zero,one_mul];have z:=(Nat.floor_lt_one yp).mpr yu;omega
    rw [zero];rfl
  | succ n ih=>
    rw [pair,address_succ yp n]
    cases digit:bit y n
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero,mesh_left,Box.left,ih]
    · simp only [if_true,mesh_right,Box.right,ih]

theorem located_address {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0≤f x) (nd:Nondyadic (f x)) (n:ℕ):
    address (f x) n<2^n ∧ insideFarey (mesh n (address (f x) n)) x:=by
  obtain ⟨i,sz,lo,hi,l,r⟩:=locate hf hx n
  have strict:(2:ℝ)^n*f x<(i:ℝ)+1:=by
    apply lt_of_le_of_ne r
    intro eq
    apply nd n (i+1)
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq
  have idx:address (f x) n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) yp)).mpr ⟨l,strict⟩
  rw [idx]
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp lo,
    (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp hi⟩
def maxDen (s:ℕ→Bool) (n:ℕ):ℕ:=max (pair s n).1 (pair s n).2

theorem constant_pair (s:ℕ→Bool) (a t:ℕ) (v:Bool) (word:∀ j<t,s (a+j)=v):
    pair s (a+t)=let p:=pair s a
      if v then (p.1+t*p.2,p.2) else (p.1,p.2+t*p.1):=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq:=word t (by omega)
    have prev:=ih (fun j hj=>word j (by omega))
    rw [←Nat.add_assoc,pair.eq_2,eq,prev]
    cases v <;> simp [Nat.succ_mul] <;> omega

theorem maxDen_run (s:ℕ→Bool) (a t:ℕ) (v:Bool) (word:∀ j<t,s (a+j)=v):
    maxDen s (a+t)≤(t+1)*maxDen s a:=by
  let p:=pair s a
  let D:=maxDen s a
  have l:p.1≤D:=le_max_left ..;have r:p.2≤D:=le_max_right ..
  have lt_:=Nat.mul_le_mul_left t l;have rt:=Nat.mul_le_mul_left t r
  change max (pair s (a+t)).1 (pair s (a+t)).2 ≤ (t+1)*D
  rw [constant_pair s a t v word,Nat.succ_mul]
  cases v <;> simp only [Bool.false_eq_true,if_true,if_false] <;> apply max_le <;> dsimp only [p] at * <;> omega
def BadlyApproximable (x:ℝ):Prop:=∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q →
  c≤(q:ℝ)^2*|x-(p:ℝ)/q|
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection

theorem maxDen_grows {s:ℕ→Bool} (a t:ℕ):maxDen s (a+t)≤2^t*maxDen s a:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have step:=maxDen_run s (a+t) 1 (s (a+t)) (fun j hj=>by
      have eq:j=0:=by omega
      simp [eq])
    rw [←Nat.add_assoc,pow_succ]
    exact step.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))

theorem bounded_ratio {s:ℕ→Bool} {B:ℕ} (mix:∀ a:ℕ,Mixed s a (a+B)) (n:ℕ):
    maxDen s n≤2^B*height s n:=by
  by_cases nb:B≤n
  · let a:=n-B
    have eq:a+B=n:=Nat.sub_add_cancel nb
    have mx:=maxDen_grows (s:=s) a B
    have lo:=mixed_height (mix a)
    rw [eq] at mx lo
    exact mx.trans (Nat.mul_le_mul_left _ lo)
  · have mx:=maxDen_grows (s:=s) 0 n
    have one:height s 0=1:=rfl
    have lo:=height_mono s (Nat.zero_le n)
    rw [one] at lo
    simp only [Nat.zero_add,show maxDen s 0=1 by rfl,mul_one] at mx
    exact mx.trans ((Nat.pow_le_pow_right (by decide) (by omega : n≤B)).trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem first_high_pair {s:ℕ→Bool} {B q:ℕ} (mix:∀ a:ℕ,Mixed s a (a+B)) (qp:0<q):
    ∃ n:ℕ,q<height s n ∧ maxDen s n≤(2*2^B)*q:=by
  have grow:=sum_growth s 0 (2*q)
  simp only [Nat.zero_add,show height s 0=1 by rfl,show pair s 0=(1,1) by rfl,mul_one] at grow
  have high:=mixed_height (mix (2*q))
  have ex:∃ n:ℕ,q<height s n:=⟨2*q+B,by omega⟩
  let n:=Nat.find ex
  have yes:q<height s n:=Nat.find_spec ex
  have no (lt_:n-1<n):height s (n-1)≤q:=le_of_not_gt (Nat.find_min ex lt_)
  have nz:n≠0:=by intro z;rw [z,show height s 0=1 by rfl] at yes;omega
  have back:n-1+1=n:=by omega
  have cap:=maxDen_grows (s:=s) (n-1) 1
  rw [back] at cap
  exact ⟨n,yes,cap.trans ((Nat.mul_le_mul_left 2 ((bounded_ratio mix (n-1)).trans
    (Nat.mul_le_mul_left _ (no (by omega))))).trans_eq (by ring))⟩

theorem badly_approximable_of_mixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {B:ℕ} (mix:∀ a:ℕ,Mixed (bit x) a (a+B))
    (p q:ℕ) (qp:0<q):1≤((2*2^B:ℕ):ℝ)*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  obtain ⟨n,high,cap⟩:=first_high_pair mix qp
  have nd:Nondyadic x:=fun t j=>Orbit.no_left_dyadic hf half fx t j
  have xu:x<1:=by linarith [half.2]
  obtain ⟨sz,loc⟩:=located_address hf ⟨half.1.le,xu.le⟩ (by rw [fx];exact half.1.le) (by rwa [fx]) n
  rw [fx] at sz loc
  unfold height at high
  unfold maxDen at cap
  rw [pair_address half.1.le xu] at high cap
  have gap:=MinkowskiSeparation.Bisection.one_gap (p:=p) qp (oriented n _ sz) high (le_max_left _ _ |>.trans cap) (le_max_right _ _ |>.trans cap) loc
  push_cast at gap ⊢
  convert gap using 1 <;> ring

end MinkowskiSeparation.MixedGrowth


namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def recurrentDigits (s:ℕ→Bool):Prop:=∀ n:ℕ,∀ v:Bool,∃ j≥n,s j=v

def zeroSpacing (s:ℕ→Bool) (low high:ℕ):Prop:=∃ T:ℕ,∀ m≥T,s m=false →
    ∃ d:ℕ,low≤d ∧ d≤high ∧ s (m+d)=false ∧ ∀ j:ℕ,0 < j → j < d → s (m+j)=true

theorem oriented_spacing {s:ℕ→Bool} (contact:contactWords s) (recur:recurrentDigits s):zeroSpacing s 4 6:=by
  obtain ⟨T,free_⟩:=contact
  obtain ⟨M,mt,bit_⟩:=recur T true
  have isolated (m:ℕ) (late:M≤ m):s m=false → s (m+1)=true:=by
    induction m,late using Nat.le_induction with
    | base=>simp [bit_]
    | succ j late ih=>
      intro zero
      have prev:s j=true:=by cases eq:s j <;> simp_all
      cases next:s (j+1+1)
      · exfalso;apply (free_ j (by omega)).1
        simp [block,prev,zero,next]
      · rfl
  refine ⟨M,?_⟩
  intro m late zero
  obtain ⟨_,no010,no0110,no6⟩:=free_ m (by omega)
  have one:s (m+1)=true:=isolated m late zero
  have two:s (m+2)=true:=by
    cases eq:s (m+2)
    · exfalso;apply no010;simp [block,zero,one,eq]
    · rfl
  have three:s (m+3)=true:=by
    cases eq:s (m+3)
    · exfalso;apply no0110;simp [block,zero,one,two,eq]
    · rfl
  cases four:s (m+4)
  · exact ⟨4,by decide,by decide,four,by intro j pos lim;interval_cases j <;> assumption⟩
  cases five:s (m+5)
  · exact ⟨5,by decide,by decide,five,by intro j pos lim;interval_cases j <;> assumption⟩
  cases six:s (m+6)
  · exact ⟨6,by decide,by decide,six,by intro j pos lim;interval_cases j <;> assumption⟩
  · exfalso;apply no6;simp [block,zero,one,two,three,four,five,six]
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords

theorem nondyadic_recurrent {x:ℝ} (xp:0≤x) (nd:Nondyadic x):recurrentDigits (bit x):=by
  intro a v
  by_contra! no
  let side:= !v
  have same (j:ℕ):bit x (a+j)=side:=by have h:=no (a+j) (by omega);cases v <;> cases e:bit x (a+j) <;> simp_all [side]
  let i:=sideIndex (address x a) side
  let gap:=|x-(i:ℝ)/2^a|
  have gp:0 < gap:=abs_pos.mpr (sub_ne_zero.mpr (nd a i))
  obtain ⟨t,grow⟩:=pow_unbounded_of_one_lt (1/gap) (by norm_num : (1:ℝ) < 2)
  have word:=constant_word xp side a t (fun j _=>same j)
  change sideIndex (address x (a+t)) side=2^t*i at word
  have near:=MinkowskiSeparation.MixedGrowth.near_edge xp (a+t) side
  rw [word,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) a t] at near
  have cancel:(2:ℝ)^t*i/(2^a*2^t)=(i:ℝ)/2^a:=by field_simp
  rw [cancel] at near
  have upper:gap≤1/(2:ℝ)^t:=near.trans (one_div_le_one_div_of_le (by positivity)
    (by have h:1≤(2:ℝ)^a:=one_le_pow₀ (by norm_num);nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤(2:ℝ)^t by positivity)]))
  exact (not_lt_of_ge ((le_div_iff₀ (show (0:ℝ) < 2^t by positivity)).mp upper))
    (by simpa only [mul_comm] using (div_lt_iff₀ gp).mp grow)

theorem recurrence_flip {s:ℕ→Bool} (rec_:recurrentDigits s):recurrentDigits (fun n=> !s n):=by
  intro n v;obtain ⟨j,jn,val⟩:=rec_ n (!v);exact ⟨j,jn,by simp [val]⟩

theorem spacing_mix {s:ℕ→Bool} (space_:zeroSpacing s 4 6) (rec_:recurrentDigits s):
    ∃ B:ℕ,∀ m:ℕ,Mixed s m (m+B):=by
  obtain ⟨T,gaps⟩:=space_
  obtain ⟨Z,zt,first⟩:=rec_ T false
  have covered (j:ℕ) (late:Z≤j):∃ i:ℕ,Z≤ i ∧ i≤j ∧ s i=false ∧ j < i+6:=by
    induction j,late using Nat.le_induction with
    | base=>exact ⟨Z,le_rfl,le_rfl,first,by omega⟩
    | succ j late ih=>
      obtain ⟨i,zi,ij,iz,near⟩:=ih
      obtain ⟨d,dl,du,last,_⟩:=gaps i (by omega) iz
      by_cases past:i+d≤j+1
      · exact ⟨i+d,by omega,past,last,by omega⟩
      · exact ⟨i,zi,by omega,iz,by omega⟩
  have witness (a:ℕ) (large:Z≤a):Mixed s a (a+8):=by
    obtain ⟨i,zi,ia,iz,close⟩:=covered (a+5) (by omega)
    obtain ⟨d,dl,du,_,next⟩:=gaps i (by omega) iz
    intro v;cases v
    · exact ⟨i,by omega,by omega,iz⟩
    · exact ⟨i+1,by omega,by omega,next 1 (by decide) (by omega)⟩
  refine ⟨Z+8,?_⟩
  intro a v
  obtain ⟨j,low,hi,bit_⟩:=witness (max a Z) (le_max_right ..) v
  exact ⟨j,(le_max_left ..).trans low,by omega,bit_⟩

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem signed_bad_of_mix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {B:ℕ} (mix:∀ m:ℕ,Mixed (bit x) m (m+B)):
    BadlyApproximable x:=by
  let C:ℝ:=(2*2^B:ℕ)
  have cp:0 < C:=by dsimp [C];positivity
  refine ⟨min (1/C) x,lt_min (by positivity) half.1,?_⟩
  intro p q qp
  cases p with
  | ofNat k=>
    apply (min_le_left ..).trans
    apply (div_le_iff₀ cp).mpr
    have h:=badly_approximable_of_mixed hf half fx mix k q qp
    change 1≤C*(q:ℝ)^2*|x-(k:ℝ)/q| at h
    change 1≤(q:ℝ)^2*|x-((k:ℤ):ℝ)/q| *C
    rw [Int.cast_natCast];linarith only [h]
  | negSucc k=>
    apply (min_le_right ..).trans
    have nz:((Int.negSucc k:ℤ):ℝ)≤0:=by rw [Int.cast_negSucc];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
    have dx:=div_nonpos_of_nonpos_of_nonneg nz (show (0:ℝ)≤q by positivity)
    have sep:x≤|x-((Int.negSucc k:ℤ):ℝ)/q|:=(show x≤x-((Int.negSucc k:ℤ):ℝ)/q by linarith only [dx]).trans (le_abs_self _)
    have one:1≤(q:ℝ):=by exact_mod_cast qp
    exact sep.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one))

theorem tangent_badly_approximable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):BadlyApproximable x:=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have recur:=nondyadic_recurrent half.1.le nd
  rcases contact with peak|valley
  · have words:=max_forbidden hf ⟨half.1.le,by linarith [half.2]⟩ fx nd peak
    obtain ⟨B,mix⟩:=spacing_mix (oriented_spacing words recur) recur
    exact signed_bad_of_mix hf half fx mix
  · have recur':=recurrence_flip recur
    obtain ⟨B,mix⟩:=spacing_mix (oriented_spacing (min_forbidden hf win fx valley) recur') recur'
    apply signed_bad_of_mix hf half fx (B:=B)
    intro m v;obtain ⟨j,low,hi,val⟩:=mix m (!v)
    exact ⟨j,low,hi,by simpa using congrArg Bool.not val⟩

end MinkowskiSeparation.MixedGrowth.Chords


namespace MinkowskiSeparation.Jump
def Reach (s:Box) := ∃ n i:ℕ,i<2^n ∧ s=mesh n i
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.Chart
open OMA.S_oeis_a048820 Set
noncomputable def frac (s:Box) (u v:ℝ) := ((s.a:ℝ)*u+s.c*v)/((s.b:ℝ)*u+s.d*v)
def ChartLaw (s:Box) := ∀ f:ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ u v:ℝ,0≤u → 0≤v → 0<u+v →
  (s.m:ℝ)*f (frac s u v)=s.j+f (v/(u+v))

private theorem lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f (v/((u+v)+v))=f (v/(u+v)) := by
  let t:=v/(u+v)
  have ht:t∈Icc (0:ℝ) 1:=⟨div_nonneg hv hp.le,(div_le_one hp).mpr (by linarith)⟩
  have e : t/(1+t)=v/((u+v)+v):=by
    dsimp [t]; field_simp [hp.ne',show u+v+v≠0 by linarith]
  have a:=hf.2.2.2.2 t ht
  rw [e] at a;linarith

private theorem upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f ((u+v)/(u+(u+v)))=1+f (v/(u+v)) := by
  have qp:0<u+(u+v):=by linarith
  have a:=lower hf hv hu (by linarith : 0<v+u)
  have hz:u/(v+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have hw:u/((v+u)+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have e : 1-u/(v+u)=v/(u+v):=by field_simp [hp.ne',show v+u≠0 by linarith];ring
  have g : 1-u/((v+u)+u)=(u+v)/(u+(u+v)):=by field_simp [qp.ne',show v+u+u≠0 by linarith];ring
  have s:=hf.2.2.2.1 _ hz
  have r:=hf.2.2.2.1 _ hw
  rw [e] at s;rw [g] at r;linarith

private theorem child_left {s:Box} (h:ChartLaw s) : ChartLaw s.left := by
  intro f hf u v hu hv hp
  have a:=h f hf (u+v) v hp.le hv (by linarith)
  have e:frac s.left u v=frac s (u+v) v:=by unfold frac;simp only [Box.left,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.left,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,lower hf hu hv hp]

private theorem child_right {s:Box} (h:ChartLaw s) : ChartLaw s.right := by
  intro f hf u v hu hv hp
  have a:=h f hf u (u+v) hu hp.le (by linarith)
  have e:frac s.right u v=frac s u (u+v):=by unfold frac;simp only [Box.right,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.right,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [a,upper hf hu hv hp]

theorem mesh_conjugacy (n i:ℕ) (hi:i<2^n) : ChartLaw (mesh n i) := by
  induction n generalizing i with
  | zero=>
    have e:i=0:=by simpa using hi
    subst i;rw [mesh_zero]
    intro f hf u v _ _ _
    simp [root,frac]
  | succ n ih=>
    have small:i/2<2^n:=by rw [pow_succ] at hi;omega
    by_cases even:i%2=0
    · have e : i=2*(i/2):=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).left:=by nth_rw 1 [e];exact mesh_left ..
      rw [box_];exact child_left (ih _ small)
    · have e : i=2*(i/2)+1:=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
      rw [box_];exact child_right (ih _ small)

theorem reach_conjugacy {s:Box} (r:Jump.Reach s) : ChartLaw s := by
  obtain ⟨n,i,hi,rfl⟩:=r
  exact mesh_conjugacy n i hi
end MinkowskiSeparation.Chart
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

noncomputable def ordinate (f:ℝ→ℝ) (z:ℝ):ℝ:=f (z/(1+z))
noncomputable def weight (s:Box) (z:ℝ):ℝ:=s.b+s.d*z
noncomputable def ray (s:Box) (z:ℝ):ℝ:=Chart.frac s 1 z
noncomputable def slope (s:Box) (z:ℝ):ℝ:=(s.m:ℝ)/(weight s z)^2
def Supports (F:ℝ→ℝ) (z L:ℝ):Prop:=∀ r:ℝ,0 ≤ r → F r-F z ≤ L*(r-z)

theorem ray_difference {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:weight s r≠0) (hz:weight s z≠0):
    ray s r-ray s z=(r-z)/(weight s r*weight s z):=by
  have unit:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  simp only [ray,Chart.frac,mul_one,weight] at *
  rw [div_sub_div _ _ hr hz]
  congr 1
  linear_combination (r-z)*unit

theorem ray_below_tangent {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:0 < weight s r) (hz:0 < weight s z):
    ray s r-ray s z ≤ (r-z)/(weight s z)^2:=by
  rw [ray_difference det hr.ne' hz.ne']
  apply (div_le_div_iff₀ (mul_pos hr hz) (sq_pos_of_pos hz)).mpr
  rw [pow_two,←mul_assoc,←mul_assoc]
  apply (mul_le_mul_iff_left₀ hz).mpr
  dsimp [weight]
  nlinarith only [mul_nonneg (Nat.cast_nonneg s.d) (sq_nonneg (r-z))]

theorem chart_support {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (reach:Jump.Reach s)
    (det:s.b*s.c=s.a*s.d+1) (bp:0 < s.b) {z:ℝ} (pos:0 ≤ z)
    (equal:f (ray s z)=ray s z) (below:∀ r:ℝ,0 ≤ r → f (ray s r) ≤ ray s r):
    Supports (ordinate f) z (slope s z):=by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wz:0 < weight s z:=by unfold weight;positivity
  have value (t:ℝ) (p:0 ≤ t):(s.m:ℝ)*f (ray s t)=s.j+ordinate f t:=
    Chart.reach_conjugacy reach f hf 1 t (by norm_num) p (by linarith)
  have a:=value r rp
  have b:=value z pos
  rw [equal] at b
  have ub:=mul_le_mul_of_nonneg_left (below r rp) (Nat.cast_nonneg (α:=ℝ) s.m)
  have cr:=mul_le_mul_of_nonneg_left (ray_below_tangent det wr wz) (Nat.cast_nonneg (α:=ℝ) s.m)
  unfold slope
  rw [div_mul_eq_mul_div]
  rw [mul_div_assoc'] at cr
  linarith only [a,b,ub,cr]

theorem support_order {F:ℝ→ℝ} {r z L M:ℝ} (rp:0 ≤ r) (zp:0 ≤ z) (ord:r < z)
    (first:Supports F r L) (second:Supports F z M):M ≤ L:=by
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr ord)).mp
  linarith only [first z zp,second r rp]

end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology

noncomputable def param (s:Box) (x:ℝ):ℝ:=(s.b*x-s.a)/(s.c-s.d*x)

theorem param_at_point {s:Box} {x:ℝ} (bp:0 < s.b) (dp:0 < s.d)
    (l:(s.a:ℝ)/s.b < x) (r:x < (s.c:ℝ)/s.d):
    0 < param s x ∧ ray s (param s x)=x:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have L:0 < s.b*x-s.a:=by linarith only [(div_lt_iff₀ b).mp l]
  have R:0 < s.c-s.d*x:=by linarith only [(lt_div_iff₀ d).mp r]
  have pos:0 < param s x:=div_pos L R
  refine ⟨pos,?_⟩
  have e:(s.c-s.d*x)*param s x=s.b*x-s.a:=by
    rw [mul_comm,param,div_mul_cancel₀ _ R.ne']
  change (s.a*1+s.c*param s x)/(s.b*1+s.d*param s x)=x
  apply (div_eq_iff (by positivity : (s.b:ℝ)*1+s.d*param s x≠0)).mpr
  linarith only [e]

theorem ray_in_box {s:Box} (bp:0 < s.b) (dp:0 < s.d) (det:s.b*s.c=s.a*s.d+1)
    {r:ℝ} (rp:0 ≤ r): (s.a:ℝ)/s.b ≤ ray s r ∧ ray s r ≤ (s.c:ℝ)/s.d:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have w:0 < (s.b:ℝ)*1+s.d*r:=by positivity
  have delta:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  unfold ray Chart.frac
  constructor
  · apply (div_le_div_iff₀ b w).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (s.b:ℝ)*s.c-s.a*s.d by linarith) rp]
  · apply (div_le_div_iff₀ w d).mpr
    linarith only [delta]

theorem fixed_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n
    i < 2^n ∧ point n i < x ∧ x < point n (i+1):=by
  obtain ⟨fit,L,R⟩:=fixed_cell hf unit fx nd n
  have avoid (j:ℕ) (size:j ≤ 2^n):point n j≠x:=by
    intro eq
    have v:=(mesh_value hf size).2
    rw [eq,fx] at v
    exact nd n j v
  exact ⟨fit,L.lt_of_ne (avoid _ fit.le),R.lt_of_ne (avoid _ (by omega)).symm⟩

theorem eventual_support {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,let s:=mesh m (address x m); let z:=param s x
      0 < z ∧ ray s z=x ∧ Supports (ordinate f) z (slope s z):=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v ≤ f x-x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late
  let i:=address x m
  let s:=mesh m i
  obtain ⟨fit,L,R⟩:=fixed_interior hf unit fx nd m
  have bp:0 < s.b:=positive m i
  have ep:0 < s.d:=positive m (i+1)
  have det:=oriented m i fit
  obtain ⟨zp,atX⟩:=param_at_point (s:=s) bp ep L R
  refine ⟨zp,atX,chart_support hf ⟨m,i,fit,rfl⟩ det bp zp.le (by rw [atX,fx]) ?_⟩
  intro r rp
  obtain ⟨p,q⟩:=ray_in_box bp ep det rp
  change point m i ≤ ray s r at p
  change ray s r ≤ point m (i+1) at q
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ) ≤ m:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  change point m i < x at L
  change x < point m (i+1) at R
  have near:ray s r∈Metric.ball x δ:=by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [p,q,L,R,width,small]
  have val:=ball near
  change f (ray s r)-ray s r ≤ f x-x at val
  linarith only [val,fx]

end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set
theorem badly_reflect {x:ℝ} (bad:BadlyApproximable x):BadlyApproximable (1-x):=by
  obtain ⟨c,cp,all_⟩:=bad
  refine ⟨c,cp,?_⟩
  intro p q qp
  have h:=all_ ((q:ℤ)-p) q qp
  have nz:(q:ℝ)≠0:=by exact_mod_cast qp.ne'
  rw [Int.cast_sub,Int.cast_natCast] at h
  have id:1-x-(p:ℝ)/q= -(x-((q:ℝ)-p)/q):=by field_simp;ring
  rwa [id,abs_neg]

end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem bad_dilate_sub {x : ℝ} (bad : BadlyApproximable x) (A j : ℕ) (pos : 0 < A) :
    BadlyApproximable ((A:ℝ)*x-j) := by
  obtain ⟨c,cp,all_⟩:=bad
  have ap:(0:ℝ) < A:=by exact_mod_cast pos
  refine ⟨c/A,div_pos cp ap,?_⟩
  intro p q qp
  have qr:(0:ℝ) < q:=by exact_mod_cast qp
  have h:=all_ (p+(j:ℤ)*q) (A*q) (Nat.mul_pos pos qp)
  push_cast at h
  have eq:(A:ℝ)*x-j-p/q=A*(x-(p+j*q)/(A*q)):=by field_simp;ring
  rw [eq,abs_mul,abs_of_pos ap]
  apply (div_le_iff₀ ap).mpr
  linarith only [h]

theorem support_at_fixed_max {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (unit : x∈Ico (0:ℝ) 1) (fx : f x=x) (nd : Nondyadic x) (bad : BadlyApproximable x)
    (peak : IsLocalMax (fun t=>f t-t) x) :
    ∃ z slope_ : ℝ,0 < z ∧ 0 < slope_ ∧ Supports (ordinate f) z slope_ ∧ BadlyApproximable (ordinate f z) := by
  obtain ⟨m,support⟩:=eventual_support hf unit fx nd peak
  let s:=mesh m (address x m)
  let z:=param s x
  obtain ⟨zp,atX,line⟩:=support m le_rfl
  have fit:address x m < 2^m:=(fixed_interior hf unit fx nd m).1
  have b:0 < s.b:=positive m _
  have sp:0 < slope s z:=by
    unfold slope weight
    have mp:0 < (s.m:ℝ):=by change 0 < ((2^m:ℕ):ℝ);positivity
    have bp:(0:ℝ) < s.b:=by exact_mod_cast b
    change 0 < z at zp
    positivity
  have value:((s.m:ℝ)*f (ray s z))=s.j+ordinate f z:=
    Chart.mesh_conjugacy m _ fit f hf 1 z (by norm_num) zp.le (by linarith only [zp])
  change ray s z=x at atX
  rw [atX,fx] at value
  have eq:ordinate f z=(s.m:ℝ)*x-s.j:=by linarith only [value]
  exact ⟨z,slope s z,zp,sp,line,eq ▸ bad_dilate_sub bad s.m s.j (Nat.two_pow_pos m)⟩

theorem support_at_fixed_contact {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (win : x∈Ioo (5/12:ℝ) (3/7)) (fx : f x=x)
    (contact : IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) :
    ∃ z slope_ : ℝ,0 < z ∧ 0 < slope_ ∧ Supports (ordinate f) z slope_ ∧ BadlyApproximable (ordinate f z) := by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have bad:=tangent_badly_approximable hf win fx contact
  have nd:Nondyadic x:=fun n i=>Orbit.no_left_dyadic hf half fx n i
  rcases contact with peak|valley
  · exact support_at_fixed_max hf ⟨dom.1,by linarith [half.2]⟩ fx nd bad peak
  · have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith [win.1],by linarith [win.2]⟩
    exact support_at_fixed_max hf ⟨by linarith [dom.2],by linarith [half.1]⟩
      (by rw [hf.2.2.2.1 x dom,fx]) (nondyadic_reflect dom.1 nd) (badly_reflect bad)
      (reflected_maximum hf wide fx valley)

end MinkowskiSeparation.MixedGrowth.Chords

open MinkowskiSeparation.MixedGrowth.Chords MinkowskiLocalSlopes.Mesh Set
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H2_R1.H3 := by
  intro f hf x win fx ct
  obtain ⟨z,L,zp,lp,line,bad⟩:=support_at_fixed_contact hf win fx ct
  have dom:z/(1+z)∈Icc (0:ℝ) 1:=⟨div_nonneg zp.le (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have pos:=Orbit.increasing hf (show (0:ℝ)∈Icc 0 1 by simp) dom dom.1
  rw [hf.2.1] at pos
  exact ⟨z,L,zp,lp,pos,line,bad⟩
