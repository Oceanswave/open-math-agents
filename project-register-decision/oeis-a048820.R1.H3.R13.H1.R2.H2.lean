import OMAReductions.R_oeis_a048820_R1_H3_R13_H1_R2
/-! Two finite certificates decide an individual sibling whenever all lower fixed points cross the diagonal. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection.Fourfold
end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.Witnesses
end MinkowskiSeparation.Witnesses
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiConstruction
end MinkowskiConstruction

-- CapturedTuple
namespace CapturedTuple
open Set OMA.S_oeis_a048820
lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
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
def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z
theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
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
theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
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
theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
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
end CapturedTuple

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
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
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

-- DyadicOrbit
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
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
end MinkowskiLocalSlopes.Mesh.Orbit

-- DyadicFiber
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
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
theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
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
theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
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

-- DyadicMixing
namespace MinkowskiSeparation.MixedGrowth
noncomputable def address (y:ℝ) (n:ℕ):ℕ:=⌊(2:ℝ)^n*y⌋₊
theorem cell_address {y:ℝ} (yp:0≤y) (n:ℕ):
    (address y n:ℝ)≤(2:ℝ)^n*y ∧ (2:ℝ)^n*y<(address y n:ℝ)+1:=
  ⟨Nat.floor_le (mul_nonneg (by positivity) yp),Nat.lt_floor_add_one _⟩
end MinkowskiSeparation.MixedGrowth

-- CenteredItinerary
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1
end MinkowskiSeparation.CenterGrowth

-- LiveFareyPaths
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh
def Track (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ s.c ∧ (s.j:ℝ) ≤ s.m*x ∧ (s.m:ℝ)*x ≤ s.j+1
def Touch (s:Box) := 27549*s.m ≤ 65536*(s.j+1) ∧ 65536*s.j ≤ 27550*s.m
def Live (s:Box) := Touch s ∧ s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.c*s.m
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
end MinkowskiSeparation.CenterGrowth

-- NontrivialFixedIrrational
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

-- FiniteDiagonalPruning
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem dyadic_small (n:ℕ) : (1:ℝ)/2^n≤1/((n:ℝ)+1):=by
  have aux : n+1≤2^n:=by induction n with
                           | zero=>decide
                           | succ n ih=>rw [pow_succ];omega
  have real_ : (n:ℝ)+1≤2^n:=by exact_mod_cast aux
  exact one_div_le_one_div_of_le (by positivity) real_
theorem live_vertex_dist {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (hi:i<2^n)
    {z:ℝ} (hit:Located n i z) (live:Live (mesh n i)) :
    |point n i-z|≤2/((n:ℝ)+1) ∧ |f (point n i)-z|≤1/((n:ℝ)+1):=by
  obtain ⟨w,⟨left,right,down,up⟩,_⟩:=track_of_live hi live
  have b : 0<((mesh n i).b:ℝ):=by exact_mod_cast positive n i
  have d : 0<((mesh n i).d:ℝ):=by exact_mod_cast positive n (i+1)
  have l : point n i≤w:=(div_le_iff₀ b).mpr left
  have r : w≤point n (i+1):=(le_div_iff₀ d).mpr right
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i hi
  have m : 0<(2:ℝ)^n:=by positivity
  change (i:ℝ)≤((2^n:ℕ):ℝ)*w at down
  change ((2^n:ℕ):ℝ)*w≤(i:ℝ)+1 at up
  push_cast at down up
  have wl : (i:ℝ)/2^n≤w:=(div_le_iff₀ m).mpr (by linarith only [down])
  have wu : w≤((i:ℝ)+1)/2^n:=(le_div_iff₀ m).mpr (by linarith only [up])
  have zl : (i:ℝ)/2^n≤z:=(div_le_iff₀ m).mpr (by linarith only [hit.1])
  have zu : z≤((i:ℝ)+1)/2^n:=(le_div_iff₀ m).mpr (by linarith only [hit.2])
  rw [add_div] at wu zu
  have small:=dyadic_small n
  have dbl : (2:ℝ)/((n:ℝ)+1)=1/((n:ℝ)+1)+1/((n:ℝ)+1):=by ring
  obtain ⟨_,image⟩:=mesh_value hf hi.le
  rw [image,dbl]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [l,r,width,wl,wu,zl,zu,small,show 0≤(1:ℝ)/((n:ℝ)+1) by positivity]
end MinkowskiSeparation.CenterGrowth

-- CompactCellExclusion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)
theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]
/-- Both closed dyadic intervals meet, including when they share an endpoint. -/
def overlaps (n i k j:ℕ) : Prop := i*2^k≤(j+1)*2^n ∧ j*2^n≤(i+1)*2^k
theorem overlap_iff (n i k j:ℕ) : overlaps n i k j ↔ ∃ z:ℝ,z∈cell n i ∧ z∈cell k j:=by
  have pn:0<(2:ℝ)^n:=by positivity
  have pk:0<(2:ℝ)^k:=by positivity
  have a: ((i:ℝ)/2^n≤((j:ℝ)+1)/2^k) ↔ i*2^k≤(j+1)*2^n:=by
    rw [div_le_div_iff₀ pn pk];norm_cast
  have b: ((j:ℝ)/2^k≤((i:ℝ)+1)/2^n) ↔ j*2^n≤(i+1)*2^k:=by
    rw [div_le_div_iff₀ pk pn];norm_cast
  change (_ ∧ _) ↔ _
  rw [←a,←b]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨max ((i:ℝ)/2^n) ((j:ℝ)/2^k),⟨le_max_left ..,max_le (by gcongr;linarith) v⟩,
      ⟨le_max_right ..,max_le u (by gcongr;linarith)⟩⟩
  · rintro ⟨z,⟨l,r⟩,⟨lx,rx⟩⟩
    exact ⟨l.trans rx,lx.trans r⟩
/-- Uniform eventual exclusion on every compact set disjoint from the fixed points. -/
theorem compact_pruning {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {K:Set ℝ}
    (comp:IsCompact K) (dom:K⊆Icc 0 1) (none:∀ z∈K,f z≠z) :
    ∃ N:ℕ,∀ n≥N,∀ i:ℕ,i<2^n → (∃ z∈K,z∈cell n i) → ¬Live (mesh n i):=by
  have continuous:ContinuousOn (fun z=>|f z-z|) K:=((hf.1.mono dom).sub continuousOn_id).abs
  obtain ⟨gap,pos,lower⟩:=comp.exists_forall_le' continuous (a:=0) (fun z hz=>abs_pos.mpr (sub_ne_zero.mpr (none z hz)))
  have uni:=isCompact_Icc.uniformContinuousOn_of_continuous hf.1
  obtain ⟨δ,dp,close⟩:=Metric.uniformContinuousOn_iff.mp uni (gap/2) (by linarith)
  let s:=min δ (gap/2)
  have sp:0<s:=lt_min dp (by linarith)
  obtain ⟨N,big⟩:=exists_nat_gt (2/s)
  refine ⟨N,?_⟩
  rintro n hn i hi ⟨z,hz,hit⟩ live
  have nn:(N:ℝ)≤n:=by exact_mod_cast hn
  have bound:2/((n:ℝ)+1)<s:=by
    apply (div_lt_iff₀ (by positivity)).mpr
    have b:=(div_lt_iff₀ sp).mp big
    nlinarith only [b,mul_le_mul_of_nonneg_right nn sp.le,sp]
  obtain ⟨l,r⟩:=live_vertex_dist hf hi (mem_cell.mp hit) live
  have d:dist (point n i) z<δ:=by rw [Real.dist_eq];exact (l.trans_lt bound).trans_le (min_le_left ..)
  have near:=close _ (mesh_value hf hi.le).1 z (dom hz) d
  rw [Real.dist_eq,abs_sub_comm] at near
  have one:1/((n:ℝ)+1)≤2/((n:ℝ)+1):=by gcongr <;> norm_num
  have far:|f (point n i)-z|<gap/2:=((r.trans one).trans_lt bound).trans_le (min_le_right ..)
  have tri:=abs_sub_le (f z) (f (point n i)) z
  have gz:=lower z hz
  change gap≤|f z-z| at gz
  linarith only [tri,gz,near,far]
theorem fixed_live {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (hz:z∈cell 16 27549)
    (fixed:f z=z) (n:ℕ) : ∃ i:ℕ,i<2^n ∧ z∈cell n i ∧ Live (mesh n i):=by
  have win:=mem_cell.mp hz
  norm_num [Located] at win
  have domain:z∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨i,hi,l,r,L,R⟩:=locate hf domain n
  rw [fixed] at L R
  refine ⟨i,hi,mem_cell.mpr ⟨L,R⟩,live_of_track (x:=z) ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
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
end MinkowskiSeparation.Bisection

-- SignedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def takeLeft (s:Box) : Prop := 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d)
instance (s:Box) : Decidable (takeLeft s):=by unfold takeLeft;infer_instance
def path : ℕ→Box
  | 0=>⟨520,1237,293,697,27549,65536⟩
  | n+1=>let s:=path n; if takeLeft s then s.left else s.right
def sibling (n:ℕ) := let s:=path n; if takeLeft s then 2*s.j+1 else 2*s.j
def bracket (n:ℕ) := cell (16+n) (path n).j
def discarded (n:ℕ) := cell (16+n+1) (sibling n)
theorem shape (n:ℕ) : path n=mesh (16+n) (path n).j ∧ (path n).j<2^(16+n):=by
  induction n with
  | zero=>exact ⟨by decide +kernel,by decide⟩
  | succ n ih=>
    let s:=path n
    have eq:s=mesh (16+n) s.j:=ih.1
    have size:s.j<2^(16+n):=ih.2
    change (if takeLeft s then s.left else s.right)=mesh (16+n+1) (if takeLeft s then s.left else s.right).j ∧
      (if takeLeft s then s.left else s.right).j<2^(16+n+1)
    split
    · change s.left=mesh (16+n+1) (2*s.j) ∧ 2*s.j<2^(16+n+1)
      rw [mesh_left,←eq,pow_succ];exact ⟨rfl,by omega⟩
    · change s.right=mesh (16+n+1) (2*s.j+1) ∧ 2*s.j+1<2^(16+n+1)
      rw [mesh_right,←eq,pow_succ];exact ⟨rfl,by omega⟩
theorem children (n i:ℕ) : cell (n+1) (2*i) ∪ cell (n+1) (2*i+1)=cell n i:=by
  ext z
  simp only [mem_union,mem_cell,Located,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> nlinarith only [l,r]
  · rintro ⟨l,r⟩
    by_cases mid:2*((2:ℝ)^n*z) ≤ 2*i+1
    · left;constructor <;> nlinarith only [l,r,mid]
    · right;constructor <;> nlinarith only [l,r,mid]
theorem split_union (n:ℕ):bracket (n+1) ∪ discarded n=bracket n:=by
  change cell (16+n+1) (if takeLeft (path n) then (path n).left else (path n).right).j ∪
    cell (16+n+1) (if takeLeft (path n) then 2*(path n).j+1 else 2*(path n).j)=_
  by_cases h:takeLeft (path n)
  · simpa only [if_pos h,Box.left,bracket] using children (16+n) (path n).j
  · simpa only [if_neg h,Box.right,bracket,union_comm] using children (16+n) (path n).j
theorem nested (n:ℕ) : bracket (n+1)⊆bracket n:=fun _ hz=>split_union n ▸ Or.inl hz
theorem seed (n:ℕ) : bracket n⊆cell 16 27549:=
  (antitone_nat_of_succ_le (f:=bracket) nested) (Nat.zero_le n)
theorem discarded_seed (n:ℕ) : discarded n⊆cell 16 27549:=
  fun _ hz=>seed n (split_union n ▸ Or.inr hz)
theorem unit {z:ℝ} (win:z∈cell 16 27549) : z∈Ioo (0:ℝ) (1/2):=by
  have h:=mem_cell.mp win;norm_num [Located] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩
end MinkowskiSeparation.Bisection

-- SignedBisectionRegisters
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def encode (s:Box):Registers:=((s.b:ℤ),(s.d:ℤ),(s.m:ℤ)*s.a-(s.j:ℤ)*s.b,((s.j:ℤ)+1)*s.d-(s.m:ℤ)*s.c)
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def next (v:Registers) := if midpoint v ≤ 0 then left v else right v
def other (v:Registers) := if midpoint v ≤ 0 then right v else left v
def start:Registers:=(1237,697,607,302)
def registers:ℕ→Registers := Nat.rec start (fun _ v=>next v)
def possible (v:Registers):Prop:=v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1
instance (v:Registers):Decidable (possible v):=by unfold possible;infer_instance
theorem encode_left (s:Box):encode s.left=left (encode s):=by
  simp only [encode,Box.left,left,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem encode_right (s:Box):encode s.right=right (encode s):=by
  simp only [encode,Box.right,right,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem signed_decision (s:Box):midpoint (encode s) ≤ 0 ↔ takeLeft s:=by
  have id:midpoint (encode s) = (2:ℤ)*s.m*((s.a:ℤ)+s.c)-(2*(s.j:ℤ)+1)*((s.b:ℤ)+s.d):=by
    simp only [encode,midpoint];ring
  rw [id,sub_nonpos];unfold takeLeft;norm_cast
theorem encode_path (n:ℕ):encode (path n)=registers n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change encode (if takeLeft (path n) then _ else _) = next (registers n)
    rw [←ih];unfold next
    simp only [signed_decision]
    split <;> first | exact encode_left _ | exact encode_right _
def siblingBox (n:ℕ) := if takeLeft (path n) then (path n).right else (path n).left
theorem encode_sibling (n:ℕ):encode (siblingBox n)=other (registers n):=by
  rw [←encode_path];unfold other siblingBox;simp only [signed_decision]
  split <;> first | exact encode_left _ | exact encode_right _
theorem sibling_shape (n:ℕ):siblingBox n=mesh (16+n+1) (sibling n) ∧ sibling n < 2^(16+n+1):=by
  obtain ⟨eq,hi⟩:=shape n
  dsimp only [siblingBox,sibling]
  split
  · rw [mesh_right,←eq,pow_succ];exact ⟨rfl,by omega⟩
  · rw [mesh_left,←eq,pow_succ];exact ⟨rfl,by omega⟩
theorem possible_iff (s:Box):possible (encode s) ↔ s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.m*s.c:=by
  have eq:possible (encode s) ↔ (s.a:ℤ)*s.m ≤ ((s.j:ℤ)+1)*s.b ∧ (s.j:ℤ)*s.d ≤ (s.m:ℤ)*s.c:=by
    unfold possible encode
    simp only
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> nlinarith only [l,r]
  rw [eq];norm_cast
end MinkowskiSeparation.Bisection

-- SiblingExtinction
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def extinct : ℕ→Registers→Bool := Nat.rec (fun v=> !decide (possible v))
  (fun _ prev v=> !decide (possible v) || (prev (left v) && prev (right v)))
@[simp] theorem extinct_zero (v:Registers):extinct 0 v= !decide (possible v):=rfl
@[simp] theorem extinct_succ (t:ℕ) (v:Registers):extinct (t+1) v=(!decide (possible v) || (extinct t (left v) && extinct t (right v))):=rfl
theorem cell_ne (n i j:ℕ) {x:ℝ} (nd:∀ k a:ℕ,x≠(a:ℝ)/2^k)
    (a:x∈cell n i) (b:x∈cell n j) : i=j:=by
  obtain ⟨l,r⟩:=mem_cell.mp a
  obtain ⟨u,v⟩:=mem_cell.mp b
  have strict (s t:ℕ) (sm:s < t) (R:(2:ℝ)^n*x ≤ (s:ℝ)+1) (L:(t:ℝ) ≤ (2:ℝ)^n*x) : False:=by
    have step:(s:ℝ)+1 ≤ t:=by exact_mod_cast (show s+1 ≤ t from sm)
    apply nd n t
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm];linarith only [R,L,step]
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (strict i j lt r u).elim
  · exact eq
  · exact (strict j i gt v l).elim
theorem possible_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈cell 16 27549) (fx:f x=x) (n i:ℕ) (hit:x∈cell n i):possible (encode (mesh n i)):=by
  obtain ⟨j,_,c,live⟩:=fixed_live hf win fx n
  have eq:=cell_ne n i j (Orbit.no_left_dyadic hf (unit win) fx) hit c
  rw [eq]
  exact (possible_iff _).mpr ⟨live.2.1,by simpa only [Nat.mul_comm (mesh n j).m] using live.2.2⟩
theorem survives_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈cell 16 27549) (fx:f x=x) (n i t:ℕ) (hit:x∈cell n i) :
    extinct t (encode (mesh n i))=false:=by
  induction t generalizing n i with
  | zero=>simp only [extinct_zero,extinct_succ,decide_eq_true (possible_fixed hf win fx n i hit),Bool.not_true]
  | succ t ih=>
    simp only [extinct_zero,extinct_succ,decide_eq_true (possible_fixed hf win fx n i hit),Bool.not_true,Bool.false_or]
    rw [←children n i] at hit
    rcases hit with l|r
    · rw [←encode_left,←mesh_left,ih _ _ l];rfl
    · rw [←encode_right,←mesh_right,ih _ _ r,Bool.and_false]
theorem touch_of_sub {n i:ℕ} (sub:cell n i⊆cell 16 27549) : Touch (mesh n i):=by
  have h:(i:ℝ)/2^n∈cell n i:=⟨le_rfl,by gcongr;linarith⟩
  obtain ⟨a,b⟩:=(overlap_iff n i 16 27549).mpr ⟨_,h,sub h⟩
  unfold Touch
  change 27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n
  constructor
  · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm (i+1)] using b
  · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm i] using a
theorem complete_extinction {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k j:ℕ}
    (seeded:cell k j⊆cell 16 27549) (size:j < 2^k) (none:∀ x∈cell k j,f x≠x) :
    ∃ t:ℕ,extinct t (encode (mesh k j))=true:=by
  let K:=cell k j
  have dom:K⊆Icc (0:ℝ) 1:=by
    intro x hx
    obtain ⟨l,r⟩:=unit (seeded hx)
    exact ⟨l.le,by linarith⟩
  obtain ⟨N,all⟩:=compact_pruning hf (K:=K) isCompact_Icc dom none
  have stop (t n i:ℕ) (hi:i < 2^n) (sub:cell n i⊆K) (late:N ≤ n+t):
      extinct t (encode (mesh n i))=true:=by
    induction t generalizing n i with
    | zero=>
      have neg:¬possible (encode (mesh n i)):=by
        intro pos
        have h:(i:ℝ)/2^n∈cell n i:=⟨le_rfl,by gcongr;linarith⟩
        obtain ⟨l,r⟩:=(possible_iff _).mp pos
        exact all n (by omega) i hi ⟨_,sub h,h⟩ ⟨touch_of_sub (sub.trans seeded),l,by simpa only [Nat.mul_comm (mesh n i).m] using r⟩
      simp [neg]
    | succ t ih=>
      have left_sub:cell (n+1) (2*i)⊆K:=fun x hx=>sub (children n i ▸ Or.inl hx)
      have right_sub:cell (n+1) (2*i+1)⊆K:=fun x hx=>sub (children n i ▸ Or.inr hx)
      have hl:=ih (n+1) (2*i) (by rw [pow_succ];omega) left_sub (by omega)
      have hr:=ih (n+1) (2*i+1) (by rw [pow_succ];omega) right_sub (by omega)
      rw [mesh_left,encode_left] at hl
      rw [mesh_right,encode_right] at hr
      simp [hl,hr]
  exact ⟨N,stop N k j size (fun _ h=>h) (by omega)⟩
end MinkowskiSeparation.Bisection

-- AdjacentReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
theorem adjacent_change {P:ℕ→Prop} {i j:ℕ} (lt:i < j) (left:P i) (right:¬P j):
    ∃ k:ℕ,i≤k ∧ k < j ∧ P k ∧ ¬P (k+1):=by
  induction j,lt using Nat.le_induction with
  | base=>exact ⟨i,by omega,by omega,left,right⟩
  | succ j bound ih=>
    by_cases now:P j
    · exact ⟨j,by omega,by omega,now,right⟩
    · obtain ⟨k,l,h,a,b⟩:=ih now
      exact ⟨k,l,by omega,a,b⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- RegisterRootCertificates
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MixedGrowth.Chords
def straddling (v : Registers) : Bool:=decide (0≤v.2.2.1*v.2.2.2)
def findBracket : ℕ → Registers → Bool := Nat.rec (fun v=>decide (possible v) && straddling v)
  (fun _ prev v=>decide (possible v) && (straddling v || prev (left v) || prev (right v)))
theorem endpoint_sides {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) (fit : j≤2^n) :
    let y:ℝ:=(j:ℝ)/(2:ℝ)^n
    let E:ℤ:=(j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1
    (E≤0 → f y≤y) ∧ (0≤E → y≤f y) := by
  let y:ℝ:=(j:ℝ)/2^n
  have unitY:y∈Icc (0:ℝ) 1:=⟨by dsimp[y];positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast fit)⟩
  have dp:0<((vertex n j).2:ℝ):=by exact_mod_cast positive n j
  have pm:0<(2:ℝ)^n:=by positivity
  obtain ⟨px,eq⟩:=mesh_value hf fit
  change f (point n j)=y at eq
  constructor
  · intro h
    have comp:y≤point n j:=by
      unfold y point
      rw [div_le_div_iff₀ pm dp]
      have q:=sub_nonpos.mp h
      rw [mul_comm ((2:ℤ)^n)] at q
      exact_mod_cast q
    exact (Orbit.increasing hf unitY px comp).trans_eq eq
  · intro h
    have comp:point n j≤y:=by
      unfold y point
      rw [div_le_div_iff₀ dp pm]
      have q:=sub_nonneg.mp h
      rw [mul_comm ((2:ℤ)^n)] at q
      exact_mod_cast q
    exact eq.symm.le.trans (Orbit.increasing hf px unitY comp)
theorem bracket_sound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) (fit : j<2^n)
    (certificate : straddling (encode (mesh n j))=true) : ∃ x∈cell n j, f x=x := by
  let L:ℝ:=(j:ℝ)/2^n
  let R:ℝ:=((j:ℝ)+1)/2^n
  let a:ℤ:=((2^n:ℕ):ℤ)*(vertex n j).1-(j:ℤ)*(vertex n j).2
  let b:ℤ:=((j:ℤ)+1)*(vertex n (j+1)).2-((2^n:ℕ):ℤ)*(vertex n (j+1)).1
  have nonneg:0≤a*b:=of_decide_eq_true certificate
  have l:=endpoint_sides hf n j fit.le
  have r:=endpoint_sides hf n (j+1) fit
  dsimp only at l r
  simp only [Nat.cast_add,Nat.cast_one] at r
  have ls:(0≤a → f L≤L) ∧ (a≤0 → L≤f L):=by
    dsimp only [a];push_cast;constructor <;> intro h
    · exact l.1 (by linarith only [h])
    · exact l.2 (by linarith only [h])
  have rs:(b≤0 → f R≤R) ∧ (0≤b → R≤f R):=by simpa only [b,Nat.cast_pow,Nat.cast_ofNat] using r
  have l0:0≤L:=by dsimp[L];positivity
  have lr:L≤R:=by dsimp[L,R];gcongr;linarith
  have r1:R≤1:=(div_le_one (by positivity)).mpr (by exact_mod_cast fit)
  have cont : ContinuousOn (fun t=>f t-t) (cell n j):=(hf.1.mono (fun _ h=>⟨l0.trans h.1,h.2.trans r1⟩)).sub continuousOn_id
  have lc:L∈cell n j:=⟨le_rfl,lr⟩
  have rc:R∈cell n j:=⟨lr,le_rfl⟩
  have O : ((fun t=>f t-t) '' (cell n j)).OrdConnected:=(isPreconnected_Icc.image _ cont).ordConnected
  have mid:(0:ℝ)∈((fun t=>f t-t) '' (cell n j)):=by
    rcases (mul_nonneg_iff.mp nonneg) with both|both
    · exact O.out ⟨_,lc,rfl⟩ ⟨_,rc,rfl⟩ ⟨sub_nonpos.mpr (ls.1 both.1),sub_nonneg.mpr (rs.2 both.2)⟩
    · exact O.out ⟨_,rc,rfl⟩ ⟨_,lc,rfl⟩ ⟨sub_nonpos.mpr (rs.1 both.2),sub_nonneg.mpr (ls.2 both.1)⟩
  obtain ⟨x,h,eq⟩:=mid
  exact ⟨x,h,sub_eq_zero.mp eq⟩
theorem find_sound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (t n j : ℕ) (fit : j<2^n)
    (hit : findBracket t (encode (mesh n j))=true) : ∃ x∈cell n j,f x=x := by
  induction t generalizing n j with
  | zero=>exact bracket_sound hf _ _ fit (Bool.and_eq_true_iff.mp hit).2
  | succ t ih=>
    rw [findBracket] at hit
    obtain ⟨_,cert⟩:=Bool.and_eq_true_iff.mp hit
    simp only [Bool.or_eq_true] at cert
    rcases cert with (now_ | l) | r
    · exact bracket_sound hf _ _ fit now_
    · rw [←encode_left,←mesh_left] at l
      obtain ⟨x,loc,fx⟩:=ih _ _ (by rw [pow_succ];omega) l
      exact ⟨x,children n j ▸ Or.inl loc,fx⟩
    · rw [←encode_right,←mesh_right] at r
      obtain ⟨x,loc,fx⟩:=ih _ _ (by rw [pow_succ];omega) r
      exact ⟨x,children n j ▸ Or.inr loc,fx⟩
theorem no_sound_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {k j : ℕ}
    (seeded : cell k j⊆cell 16 27549) (fit : j<2^k) :
    (∃ t,extinct t (encode (mesh k j))=true) ↔ ∀ x∈cell k j,f x≠x := by
  constructor
  · rintro ⟨t,dead⟩ x h fx
    have live:=survives_fixed hf (seeded h) fx _ _ t h
    simp [dead] at live
  · exact MinkowskiSeparation.Bisection.complete_extinction hf seeded fit
end MinkowskiSeparation.Bisection.Occupancy

-- RegisterDescendantBracket
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Filter
open scoped Topology
def residual (n j : ℕ) : ℤ := (j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1
theorem sign_change_is_bracket (n i : ℕ) (flip : ¬(0<residual n i ↔ 0<residual n (i+1))) :
    straddling (encode (mesh n i))=true := by
  apply decide_eq_true
  change 0≤(((2^n:ℕ):ℤ)*(vertex n i).1-(i:ℤ)*(vertex n i).2)*
    (((i:ℤ)+1)*(vertex n (i+1)).2-((2^n:ℕ):ℤ)*(vertex n (i+1)).1)
  have e:(((2^n:ℕ):ℤ)*(vertex n i).1-(i:ℤ)*(vertex n i).2)= -residual n i:=by unfold residual;push_cast;ring
  rw [e]
  change 0≤(-residual n i)*(((i:ℤ)+1)*(vertex n (i+1)).2-((2^n:ℕ):ℤ)*(vertex n (i+1)).1)
  have er:((i:ℤ)+1)*(vertex n (i+1)).2-((2^n:ℕ):ℤ)*(vertex n (i+1)).1=residual n (i+1):=by unfold residual;push_cast;rfl
  rw [er];by_cases h:0<residual n i
  · have neg:residual n (i+1)≤0:=le_of_not_gt (fun u=>flip (iff_of_true h u))
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.le) neg
  · have pos:0<residual n (i+1):=by by_contra o;exact flip (iff_of_false h o)
    exact mul_nonneg (neg_nonneg.mpr (le_of_not_gt h)) pos.le
theorem found_at_descendant {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (t n j i : ℕ)
    (sub : cell n j⊆cell 16 27549) (fit : j<2^n)
    (lo : 2^t*j≤ i) (hi : i<2^t*(j+1)) (cert : straddling (encode (mesh (n+t) i))=true) :
    findBracket t (encode (mesh n j))=true := by
  induction t generalizing n j with
  | zero=>
    simp only [pow_zero,one_mul] at lo hi
    have same:i=j:=by omega
    subst j
    obtain ⟨x,loc,fx⟩:=bracket_sound hf n i fit cert
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (MinkowskiSeparation.Bisection.possible_fixed hf (sub loc) fx n i loc),cert⟩
  | succ t ih=>
    rw [show n+(t+1)=n+1+t by omega] at cert
    have mid:2^t*(2*j+1)=2^(t+1)*j+2^t:=by rw [pow_succ];ring
    have llim:2^t*(2*j)=2^(t+1)*j:=by rw [pow_succ];ring
    have rlim:2^t*(2*j+1+1)=2^(t+1)*(j+1):=by rw [pow_succ];ring
    have child:findBracket t (left (encode (mesh n j)))=true ∨ findBracket t (right (encode (mesh n j)))=true:=by
      by_cases h:i<2^t*(2*j+1)
      · left
        rw [←encode_left,←mesh_left]
        exact ih (n+1) (2*j) (fun y hy=>sub ((children n j) ▸ Or.inl hy)) (by rw [pow_succ];omega) (llim ▸ lo) h cert
      · right
        rw [←encode_right,←mesh_right]
        exact ih (n+1) (2*j+1) (fun y hy=>sub ((children n j) ▸ Or.inr hy)) (by rw [pow_succ];omega) (by omega) (rlim ▸ hi) cert
    have ex:∃ x∈cell n j,f x=x:=by
      rcases child with l|r
      · rw [←encode_left,←mesh_left] at l
        obtain ⟨x,mem,fx⟩:=find_sound hf t _ _ (by rw [pow_succ];omega) l
        exact ⟨_,children n j ▸ Or.inl mem,fx⟩
      · rw [←encode_right,←mesh_right] at r
        obtain ⟨x,mem,fx⟩:=find_sound hf t _ _ (by rw [pow_succ];omega) r
        exact ⟨_,children n j ▸ Or.inr mem,fx⟩
    obtain ⟨x,loc,fx⟩:=ex
    have live:=MinkowskiSeparation.Bisection.possible_fixed hf (sub loc) fx n j loc
    simp only [findBracket,decide_eq_true live,Bool.true_and,Bool.or_eq_true]
    tauto
theorem dyadic_approach {x : ℝ} (xp : 0≤x) :
    Tendsto (fun n:ℕ=>(address x n:ℝ)/2^n) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro e ep
  obtain ⟨k,big⟩:=pow_unbounded_of_one_lt (1/e) (by norm_num : (1:ℝ)<2)
  refine ⟨k,fun n hn=>?_⟩
  have p:0<(2:ℝ)^n:=by positivity
  have large:1<e*2^n:=by
    have b:= (div_lt_iff₀ ep).mp (big.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn))
    linarith only [b,mul_comm e ((2:ℝ)^n)]
  obtain ⟨l,r⟩:=cell_address xp n
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ p).mpr (by linarith only [l,mul_comm x ((2:ℝ)^n)]))),neg_sub]
  apply sub_lt_comm.mp
  exact (lt_div_iff₀ p).mpr (by nlinarith only [large,r])
end MinkowskiSeparation.Bisection.Occupancy

-- RegisterOccupancyDecision
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Filter
open scoped Topology
theorem grid_bound {k j t a : ℕ}
    (loc : (a:ℝ)/2^(k+t)∈Ioo ((j:ℝ)/2^k) (((j:ℝ)+1)/2^k)) :
    2^t*j<a ∧ a<2^t*(j+1) := by
  have scale (i:ℕ):((2^t*i:ℕ):ℝ)/2^(k+t)=(i:ℝ)/2^k:=by
    push_cast;rw [pow_add];field_simp
  have s:=scale (j+1)
  simp only [Nat.cast_add,Nat.cast_one] at s
  rw [←scale j,←s] at loc
  have pos:0<(2:ℝ)^(k+t):=by positivity
  exact ⟨by exact_mod_cast (div_lt_div_iff_of_pos_right pos).mp loc.1,by exact_mod_cast (div_lt_div_iff_of_pos_right pos).mp loc.2⟩
theorem between_signs {P:ℕ→Prop} {lo hi i j:ℕ} (li:lo≤ i) (lj:lo≤ j)
    (ir:i<hi) (jr:j<hi) (p:P i) (q:¬P j) : ∃ v:ℕ,lo≤v ∧ v<hi ∧ ¬(P v ↔ P (v+1)) := by
  rcases lt_trichotomy i j with a|a|a
  · obtain ⟨v,low,high,l,r⟩:=adjacent_change a p q
    exact ⟨v,by omega,by omega,fun h=>r (h.mp l)⟩
  · exact False.elim (q (a ▸ p))
  · obtain ⟨v,low,high,l,r⟩:=adjacent_change (P:=fun k=>¬P k) a q (not_not_intro p)
    exact ⟨v,by omega,by omega,fun h=>r (fun u=>l (h.mpr u))⟩
theorem find_at_crossing {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {k j : ℕ} (sub : cell k j⊆cell 16 27549) (fit : j<2^k)
    {x : ℝ} (hx : x∈cell k j) (fx : f x=x) (noc : ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)) : ∃ t:ℕ,findBracket t (encode (mesh k j))=true := by
  let L:ℝ:=(j:ℝ)/2^k
  let R:ℝ:=((j:ℝ)+1)/2^k
  have half:=unit (sub hx)
  have nd:=fun i=>Orbit.no_left_dyadic hf half fx k i
  have inner : x∈Ioo L R:=⟨hx.1.lt_of_ne (fun eq=>nd j eq.symm),
    hx.2.lt_of_ne (fun eq=>nd (j+1) (by simpa only [Nat.cast_add,Nat.cast_one] using eq))⟩
  have nh:=Ioo_mem_nhds inner.1 inner.2
  have pos : ∃ t∈Ioo L R,t<f t:=by
    by_contra! neg
    apply noc;left
    filter_upwards [nh] with y hy
    change f y-y≤f x-x;rw [fx];linarith only [neg y hy]
  have neg : ∃ t∈Ioo L R,f t<t:=by
    by_contra! pos
    apply noc;right
    filter_upwards [nh] with y hy
    change f x-x≤f y-y;rw [fx];linarith only [pos y hy]
  obtain ⟨u,uw,up⟩:=pos
  obtain ⟨v,vw,vp⟩:=neg
  have dom {t:ℝ} (h:t∈Ioo L R):t∈Ioo (0:ℝ) 1:=by
    have e:=unit (sub (Ioo_subset_Icc_self h));exact ⟨e.1,by linarith only [e.2]⟩
  have ct {t:ℝ} (h:t∈Ioo L R):ContinuousAt f t:=hf.1.continuousAt (Icc_mem_nhds (dom h).1 (dom h).2)
  let y (t:ℝ) (n:ℕ):ℝ:=(address t n:ℝ)/2^n
  have U:∀ᶠ n:ℕ in atTop,y u n∈Ioo L R ∧ y u n<f (y u n):=
    (dyadic_approach (dom uw).1.le) (inter_mem (Ioo_mem_nhds uw.1 uw.2) (continuousAt_id.eventually_lt (ct uw) up))
  have V:∀ᶠ n:ℕ in atTop,y v n∈Ioo L R ∧ f (y v n)<y v n:=
    (dyadic_approach (dom vw).1.le) (inter_mem (Ioo_mem_nhds vw.1 vw.2) ((ct vw).eventually_lt continuousAt_id vp))
  obtain ⟨n,⟨⟨u0,u1⟩,⟨v0,v1⟩⟩,nk⟩:=(U.and V |>.and (eventually_ge_atTop k)).exists
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le nk
  have ub:=grid_bound u0
  have vb:=grid_bound v0
  have cap:2^t*(j+1)≤2^(k+t):=by rw [pow_add,mul_comm (2^k)];exact Nat.mul_le_mul_left _ fit
  have hp:0<residual (k+t) (address u (k+t)):=by
    by_contra! h
    exact (not_lt_of_ge ((endpoint_sides hf _ _ (ub.2.le.trans cap)).1 h)) u1
  have hn:¬0<residual (k+t) (address v (k+t)):=by
    intro h
    exact (not_lt_of_ge ((endpoint_sides hf _ _ (vb.2.le.trans cap)).2 h.le)) v1
  obtain ⟨i,lo,hi,flip⟩:=between_signs (P:=fun i=>0<residual (k+t) i) ub.1.le vb.1.le ub.2 vb.2 hp hn
  exact ⟨t,found_at_descendant hf t k j i sub fit lo hi (sign_change_is_bracket _ _ flip)⟩
theorem sibling_halts {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (crosses:∀ x∈Ioo (0:ℝ) (1/2), f x=x → ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)) (n:ℕ) :
    ∃ t:ℕ,(findBracket t (other (registers n)) || extinct t (other (registers n)))=true := by
  rw [←encode_sibling,(sibling_shape n).1]
  by_cases found:∃ x∈discarded n,f x=x
  · obtain ⟨x,h,fx⟩:=found
    obtain ⟨t,cert⟩:=find_at_crossing hf (discarded_seed n) (sibling_shape n).2 h fx (crosses x (unit (discarded_seed n h)) fx)
    exact ⟨t,by simp [cert]⟩
  · obtain ⟨t,cert⟩:=(no_sound_iff hf (discarded_seed n) (sibling_shape n).2).mpr (fun x h fx=>found ⟨x,h,fx⟩)
    exact ⟨t,by simp [cert]⟩
end MinkowskiSeparation.Bisection.Occupancy
open MinkowskiSeparation.Bisection.Occupancy
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R13_H1_R2.H2 := by
  rintro ⟨f,hf,geometry⟩
  exact sibling_halts hf geometry
