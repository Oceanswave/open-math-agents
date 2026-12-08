import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R4
/-! Compact rational cover and exact equivalence with absence of a downward crossing. Credit: @Oceanswave. -/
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
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit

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

-- FareyHeightSeparation
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh
def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)
end MinkowskiSeparation.Bisection

-- MixedFareyGrowth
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
end MinkowskiSeparation.MixedGrowth

-- DyadicMixing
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
def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n
end MinkowskiSeparation.MixedGrowth

-- QuestionImageHeight
namespace MinkowskiSeparation.MixedGrowth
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
end MinkowskiSeparation.MixedGrowth

-- CenteredItinerary
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1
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

-- CompactCellExclusion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)
theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]
end MinkowskiSeparation.Bisection

-- SignedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem children (n i:ℕ) : cell (n+1) (2*i) ∪ cell (n+1) (2*i+1)=cell n i:=by
  ext z
  simp only [mem_union,mem_cell,Located,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> nlinarith only [l,r]
  · rintro ⟨l,r⟩
    by_cases mid:2*((2:ℝ)^n*z) ≤ 2*i+1
    · left;constructor <;> nlinarith only [l,r,mid]
    · right;constructor <;> nlinarith only [l,r,mid]
end MinkowskiSeparation.Bisection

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

-- SignedRowReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
open scoped Topology
def reversedRow:Prop:=∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1
def reversedGraph (f:ℝ→ℝ):Prop:=∃ a b:ℝ,5/12 < a ∧ a < b ∧ b < 3/7 ∧ a < f a ∧ f b < b
theorem row_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {U:Set ℝ} (near:U∈𝓝 x):∃ N:ℕ,∀ n≥N,∃ i:ℕ,i < 2^n ∧ point n i∈U:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨N,hn⟩:=exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro n late
  obtain ⟨i,fit,L,R,_,_⟩:=locate hf unit n
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i fit
  have small:1/((n:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (N:ℝ)*δ:=(div_lt_iff₀ dp).mp hn
    have tm:(N:ℝ) ≤ n:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  refine ⟨i,fit,ball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [L,R,width,small,dp]
theorem vertex_comparison {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i j:ℕ) (si:i ≤ 2^n) (sj:j ≤ 2^n):
    (5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
     2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1) ↔
    (5/12 < point n i ∧ point n j < 3/7 ∧ point n i < f (point n i) ∧ f (point n j) < point n j):=by
  rw [(mesh_value hf si).2,(mesh_value hf sj).2]
  have dp (v:ℕ):0 < ((vertex n v).2:ℝ):=by exact_mod_cast positive n v
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) (dp i),div_lt_div_iff₀ (dp j) (by norm_num : (0:ℝ)<7),
    div_lt_div_iff₀ (dp i) (by positivity : 0 < (2:ℝ)^n),div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) (dp j)]
  norm_cast
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by simpa only [Nat.mul_comm] using a,by simpa only [Nat.mul_comm] using b,by simpa only [Nat.mul_comm] using c,by simpa only [Nat.mul_comm] using d⟩
theorem row_iff_graph {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):reversedRow ↔ reversedGraph f:=by
  constructor
  · rintro ⟨n,i,j,ij,sz,cert⟩
    obtain ⟨lo,hi,p,q⟩:=(vertex_comparison hf n i j (by omega) sz).mp cert
    have cmp:=point_order ij.le sz
    have neq:point n i≠point n j:=by rintro eq;rw [eq] at p;exact (not_lt_of_ge p.le) q
    exact ⟨_,_,lo,cmp.lt_of_ne neq,hi,p,q⟩
  · rintro ⟨a,b,al,ab,br,fa,fb⟩
    let c:=(a+b)/2
    have ac:a < c:=by dsimp [c];linarith
    have cb:c < b:=by dsimp [c];linarith
    have inside (t:ℝ) (l:5/12 < t) (r:t < 3/7):ContinuousAt f t:=hf.1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have A:{t:ℝ | t∈Ioo (5/12) c ∧ t < f t}∈𝓝 a:=Filter.inter_mem (Ioo_mem_nhds al ac)
      (continuousAt_id.eventually_lt (inside a al (ab.trans br)) fa)
    have B:{t:ℝ | t∈Ioo c (3/7) ∧ f t < t}∈𝓝 b:=Filter.inter_mem (Ioo_mem_nhds cb br)
      ((inside b (al.trans ab) br).eventually_lt continuousAt_id fb)
    obtain ⟨N,lo⟩:=row_at hf (show a∈Icc (0:ℝ) 1 by constructor <;> linarith) A
    obtain ⟨M,hi⟩:=row_at hf (show b∈Icc (0:ℝ) 1 by constructor <;> linarith) B
    let n:=max N M
    obtain ⟨i,fi,⟨li,ic⟩,p⟩:=lo n (le_max_left ..)
    obtain ⟨j,fj,⟨cj,jr⟩,q⟩:=hi n (le_max_right ..)
    have ij:i < j:=by
      by_contra! order_
      exact (not_lt_of_ge (point_order order_ fi.le)) (ic.trans cj)
    exact ⟨n,i,j,ij,fj.le,(vertex_comparison hf n i j fi.le fj.le).mpr ⟨li,jr,p,q⟩⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- AdjacentReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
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
theorem integer_row_adjacent:reversedRow ↔ ∃ n i:ℕ,reversedEdge n i:=by
  constructor
  · rintro ⟨n,i,j,ij,fit,lo,hi,up,dn⟩
    let P:=fun k=>2^n*(vertex n k).1 < k*(vertex n k).2
    obtain ⟨k,ik,kj,pos,neg⟩:=adjacent_change (P:=P) ij up (not_lt_of_ge dn.le)
    have a:=((bounds_at n i).1.mp lo).trans_le (point_order ik (by omega))
    have b:point n (k+1) < 3/7:=(point_order (by omega : k+1≤j) fit).trans_lt ((bounds_at n j).2.mp hi)
    have a':5/12 < point n (k+1):=a.trans_le (point_order (by omega) (by omega))
    have low:5*(vertex n (k+1)).2 < 12*(vertex n (k+1)).1:=(bounds_at ..).1.mpr a'
    have high:7*(vertex n (k+1)).1 < 3*(vertex n (k+1)).2:=(bounds_at ..).2.mpr b
    have nz:=nonzero_vertex (by omega : k+1≤2^n) (by omega) (by omega)
    exact ⟨n,k,by omega,(bounds_at ..).1.mpr a,high,pos,lt_of_le_of_ne (le_of_not_gt neg) nz⟩
  · rintro ⟨n,i,fit,rest⟩
    exact ⟨n,i,i+1,by omega,by omega,rest⟩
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
end MinkowskiSeparation.MixedGrowth.Chords

-- ThinReversalExceptional
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
theorem coprime_endpoints {a b c d:ℕ} (det:b*c=a*d+1) : a.Coprime b ∧ c.Coprime d := by
  have one {k:ℕ} (left:k ∣ b*c) (right:k ∣ a*d) : k=1 := by
    have h:k ∣ (b*c-a*d):=Nat.dvd_sub left right
    rw [det] at h
    simpa using h
  constructor
  · exact one (Nat.dvd_trans (Nat.gcd_dvd_right a b) (dvd_mul_right b c))
      (Nat.dvd_trans (Nat.gcd_dvd_left a b) (dvd_mul_right a d))
  · exact one (Nat.dvd_trans (Nat.gcd_dvd_left c d) (dvd_mul_left c b))
      (Nat.dvd_trans (Nat.gcd_dvd_right c d) (dvd_mul_left d a))
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversedBirthPrecision
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
theorem birth_precision (n i:ℕ) (fit:i≤2^n):∃ h J:ℕ,h≤(vertex n i).2 ∧ J*2^n=i*2^h := by
  induction n generalizing i with
  | zero=>exact ⟨0,i,Nat.zero_le _,rfl⟩
  | succ n ih=>
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · obtain ⟨j,rfl⟩:∃ j,i=2*j:=⟨i/2,by omega⟩
      obtain ⟨h,J,low,eq⟩:=ih j (by rw [pow_succ] at fit;omega)
      refine ⟨h,J,by rwa [even_vertex],?_⟩
      rw [pow_succ,←Nat.mul_assoc,eq];ring
    · obtain ⟨j,rfl⟩:∃ j,i=2*j+1:=⟨i/2,by omega⟩
      have jf:j<2^n:=by rw [pow_succ] at fit;omega
      have b:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n j jf
      refine ⟨n+1,2*j+1,?_,rfl⟩
      rw [odd_vertex];change n+1 ≤ (vertex n j).2+(vertex n (j+1)).2;omega
def intGap (n j:ℕ):ℤ:=(j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1
theorem birth_gap {n j:ℕ} (fit:j≤2^n) (nonzero:intGap n j≠0):
    (2:ℤ)^n ≤ (2:ℤ)^(vertex n j).2*|intGap n j| := by
  obtain ⟨h,J,low,same⟩:=birth_precision n j fit
  let e:ℤ:=(J:ℤ)*(vertex n j).2-(2:ℤ)^h*(vertex n j).1
  have eq:(2:ℤ)^h*intGap n j=(2:ℤ)^n*e:=by
    have c:(J:ℤ)*2^n=j*2^h:=by exact_mod_cast same
    unfold intGap;dsimp [e]
    linear_combination -(↑(vertex n j).2:ℤ)*c
  have ne:e≠0:=by
    intro z;rw [z,mul_zero] at eq
    exact nonzero ((mul_eq_zero.mp eq).resolve_left (by positivity))
  have u:1≤|e|:=by have h:=abs_pos.mpr ne;omega
  have absEq:=congrArg abs eq
  simp only [abs_mul,abs_of_nonneg (show 0≤(2:ℤ)^h by positivity),abs_of_nonneg (show 0≤(2:ℤ)^n by positivity)] at absEq
  calc
    _ ≤ (2:ℤ)^n*|e|:=by nlinarith only [mul_le_mul_of_nonneg_left u (show 0≤(2:ℤ)^n by positivity)]
    _ = (2:ℤ)^h*|intGap n j| :=absEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) low) (abs_nonneg _)
theorem gap_budget {n i:ℕ} (rev:reversedEdge n i) :
    let b:ℤ:=(vertex n i).2
    let d:ℤ:=(vertex n (i+1)).2
    d*|intGap n i|+b*|intGap n (i+1)|+b*d=(2:ℤ)^n := by
  let b:ℤ:=(vertex n i).2
  let d:ℤ:=(vertex n (i+1)).2
  have l:(2:ℤ)^n*(vertex n i).1 < (i:ℤ)*(vertex n i).2:=by exact_mod_cast rev.2.2.2.1
  have r:((i:ℤ)+1)*(vertex n (i+1)).2 < (2:ℤ)^n*(vertex n (i+1)).1:=by exact_mod_cast rev.2.2.2.2
  have det:b*(vertex n (i+1)).1=(vertex n i).1*d+1:=by dsimp [b,d];exact_mod_cast oriented n i rev.1
  dsimp only;unfold intGap;push_cast
  rw [abs_of_pos (sub_pos.mpr l),abs_of_neg (sub_neg.mpr r)]
  change d*(_-_)+b*(-(_-_))+b*d=_
  linear_combination (2:ℤ)^n*det
theorem arithmetic_height {n i:ℕ} (rev:reversedEdge n i) :
    n+2 < (vertex n i).2+2^(vertex n i).2 ∧ n+2 < (vertex n (i+1)).2+2^(vertex n (i+1)).2 := by
  let b:ℤ:=(vertex n i).2
  let d:ℤ:=(vertex n (i+1)).2
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  have G:intGap n i>0:=by unfold intGap;apply sub_pos.mpr;exact_mod_cast rev.2.2.2.1
  have H:intGap n (i+1)<0:=by unfold intGap;apply sub_neg.mpr;exact_mod_cast rev.2.2.2.2
  have eq:d*|intGap n i|+b*|intGap n (i+1)|+b*d=(2:ℤ)^n:=gap_budget rev
  have L:=birth_gap rev.1.le G.ne'
  have R:=birth_gap rev.1 H.ne
  have dl:d<(2:ℤ)^(vertex n i).2:=by
    apply lt_of_mul_lt_mul_right (a:=|intGap n i|) _ (abs_nonneg _)
    nlinarith only [eq,L,mul_nonneg bp.le (abs_nonneg (intGap n (i+1))),mul_pos bp dp]
  have br:b<(2:ℤ)^(vertex n (i+1)).2:=by
    apply lt_of_mul_lt_mul_right (a:=|intGap n (i+1)|) _ (abs_nonneg _)
    nlinarith only [eq,R,mul_nonneg dp.le (abs_nonneg (intGap n i)),mul_pos bp dp]
  have D:(vertex n (i+1)).2<2^(vertex n i).2:=by dsimp[d] at dl;exact_mod_cast dl
  have B:(vertex n i).2<2^(vertex n (i+1)).2:=by dsimp[b] at br;exact_mod_cast br
  have A:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n i rev.1
  omega
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversedRationalInterior
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks
theorem mediant_floor {a b c d p q:ℕ} (det:b*c=a*d+1) (left:a*q<b*p) (right:p*d<c*q):b+d≤q:=by
  have L:=Nat.mul_le_mul_left d (show a*q+1≤b*p from left)
  have R:=Nat.mul_le_mul_left b (show p*d+1≤c*q from right)
  nlinarith only [L,R,congrArg (·*q) det]
end MinkowskiSeparation.MixedGrowth.Chords

-- DescendingFixedPoint
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def descentCell (n i k:ℕ): Set ℝ:=Bisection.cell (n+k) (descent n i k)
theorem descentCell_nested (n i k:ℕ):descentCell n i (k+1)⊆descentCell n i k := by
  intro z hz
  change z∈Bisection.cell (n+k) (descent n i k)
  rw [←Bisection.children]
  change z∈Bisection.cell ((n+k)+1) (reversedChild (n+k) (descent n i k)) at hz
  unfold reversedChild at hz;split at hz
  · exact Or.inl hz
  · exact Or.inr hz
theorem unique_descent_value (n i:ℕ) {x y:ℝ}
    (X:∀ k,x∈descentCell n i k) (Y:∀ k,y∈descentCell n i k):x=y:=by
  by_contra diff
  obtain ⟨k,high⟩:=pow_unbounded_of_one_lt (1/|x-y|) (by norm_num : (1:ℝ)<2)
  have ex:1 < (2:ℝ)^k*|x-y|:=(div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr diff))).mp high
  have big:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k≤n+k by omega)) (abs_nonneg (x-y))
  obtain ⟨L,R⟩:=Bisection.mem_cell.mp (X k)
  obtain ⟨L',R'⟩:=Bisection.mem_cell.mp (Y k)
  have cap:(2:ℝ)^(n+k)*|x-y|≤1:=by
    rw [←abs_of_nonneg (show 0≤(2:ℝ)^(n+k) by positivity),←abs_mul,abs_le]
    constructor <;> nlinarith only [L,R,L',R']
  linarith only [ex,big,cap]
theorem reversed_cell_images {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (inside:x∈Bisection.cell n i):
    x∈Ioo (point n i) (point n (i+1)) ∧ x∈Ioo (5/12:ℝ) (3/7) ∧ f x∈Bisection.cell n i := by
  obtain ⟨l,r,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨a,A⟩:=mesh_value hf rev.1.le
  obtain ⟨b,B⟩:=mesh_value hf rev.1
  change (i:ℝ)/2^n≤x ∧ x≤((i:ℝ)+1)/2^n at inside
  push_cast at B
  rw [←A,←B] at inside
  have X:=up.trans_le inside.1
  have Y:=inside.2.trans_lt dn
  have unit:x∈Icc (0:ℝ) 1:=⟨a.1.trans X.le,Y.le.trans b.2⟩
  have F:=Orbit.increasing hf a unit X.le
  have G:=Orbit.increasing hf unit b Y.le
  exact ⟨⟨X,Y⟩,⟨l.trans X,Y.trans r⟩,A ▸ F,B ▸ G⟩
theorem descending_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i) :
    ∃! x:ℝ,f x=x ∧ ∀ k,x∈descentCell n i k := by
  let I:=descentCell n i
  have occ (k:ℕ):(I k).Nonempty:=Set.nonempty_Icc.mpr (by
    apply div_le_div_of_nonneg_right _ (by positivity : 0≤(2:ℝ)^(n+k));linarith)
  obtain ⟨x,h⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I (descentCell_nested n i)
    occ isCompact_Icc (fun _=>isClosed_Icc)
  have X:=mem_iInter.mp h
  have Y (k:ℕ):f x∈I k:=(reversed_cell_images hf (descent_reversed rev k) (X k)).2.2
  exact ⟨x,⟨unique_descent_value n i Y X,X⟩,fun _ good=>unique_descent_value n i good.2 X⟩
theorem endpoint_toward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fixed:f x=x)
    {n i:ℕ} (rev:reversedEdge n i) (inside:x∈Bisection.cell n i):
    point n i < f (point n i) ∧ f (point n i) < x ∧ x < f (point n (i+1)) ∧ f (point n (i+1)) < point n (i+1) := by
  obtain ⟨_,_,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨g,seed,_⟩:=reversed_cell_images hf rev inside
  have xunit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have L:=Orbit.increasing hf (mesh_value hf rev.1.le).1 xunit g.1.le
  have R:=Orbit.increasing hf xunit (mesh_value hf rev.1).1 g.2.le
  rw [fixed] at L R
  have no (j:ℕ) (fit:j≤2^n):x≠f (point n j):=by
    rw [(mesh_value hf fit).2];exact Orbit.no_left_dyadic hf half fixed n j
  exact ⟨up,L.lt_of_ne (no i rev.1.le).symm,R.lt_of_ne (no (i+1) rev.1),dn⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalCrossingApproximants
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem fraction_spacing {p q a b:ℕ} (qp:0<q) (bp:0<b) (h:(p:ℝ)/q<(a:ℝ)/b):
    1/((q:ℝ)*b)≤(a:ℝ)/b-(p:ℝ)/q := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have gap:p*b<a*q:=by exact_mod_cast (div_lt_div_iff₀ Q B).mp h
  have one:(p:ℝ)*b+1≤a*q:=by exact_mod_cast (show p*b+1≤a*q from gap)
  field_simp
  linarith only [one]
theorem rational_same_side {p q a b:ℕ} {x:ℝ} (qp:0<q) (bp:0<b) (small:b≤q)
    (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    (x<(a:ℝ)/b → (p:ℝ)/q≤(a:ℝ)/b) ∧ ((a:ℝ)/b<x → (a:ℝ)/b≤(p:ℝ)/q) := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have BQ:(b:ℝ)≤q:=by exact_mod_cast small
  have small_:|x-(p:ℝ)/q|≤1/(q:ℝ)^2:=(le_div_iff₀ (sq_pos_of_pos Q)).mpr (by linarith only [approx])
  have bound:1/(q:ℝ)^2≤1/((q:ℝ)*b):=one_div_le_one_div_of_le (mul_pos Q B) (by rw [pow_two];gcongr)
  have h:=small_.trans bound
  constructor
  · intro below;by_contra! higher_
    have s:=fraction_spacing bp qp higher_
    rw [mul_comm (b:ℝ) (q:ℝ)] at s
    linarith only [s,below,h,neg_le_abs (x-(p:ℝ)/q)]
  · intro higher_;by_contra! below
    linarith only [fraction_spacing qp bp below,higher_,h,le_abs_self (x-(p:ℝ)/q)]
theorem rational_interior_sum {n i p q:ℕ} (fit:i<2^n) (qp:0<q)
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1))): (mesh n i).b+(mesh n i).d≤q := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have B:0<((mesh n i).b:ℝ):=by exact_mod_cast positive n i
  have D:0<((mesh n i).d:ℝ):=by exact_mod_cast positive n (i+1)
  apply mediant_floor (p:=p) (oriented n i fit)
  · rw [Nat.mul_comm (vertex n i).2 p];exact_mod_cast (div_lt_div_iff₀ B Q).mp inside.1
  · exact_mod_cast (div_lt_div_iff₀ Q D).mp inside.2
theorem keep_approximant_child {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {n i p q:ℕ} (rev:reversedEdge n i) (qp:0<q) {x:ℝ}
    (chosen:x∈Bisection.cell (n+1) (reversedChild n i))
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1)))
    (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    let j:=reversedChild n i
    (∃ t∈({j,j+1}:Finset ℕ),(p:ℝ)/q=point (n+1) t) ∨
      (p:ℝ)/q∈Ioo (point (n+1) j) (point (n+1) (j+1)) := by
  have sum:=rational_interior_sum rev.1 qp inside
  let m:=2*i+1
  have S:(vertex (n+1) m).2≤q:=by dsimp [m];rw [odd_vertex];exact sum
  have sides:=rational_same_side (a:=(vertex (n+1) m).1) qp (positive (n+1) m) S approx
  change (x<point (n+1) m → (p:ℝ)/q≤point (n+1) m) ∧ (point (n+1) m<x → point (n+1) m≤(p:ℝ)/q) at sides
  have ch:reversedEdge (n+1) (reversedChild n i):=child_on_edge rev
  have child: x∈Ioo (point (n+1) (reversedChild n i)) (point (n+1) (reversedChild n i+1)):=(reversed_cell_images hf ch chosen).1
  have even_ (j:ℕ):point (n+1) (2*j)=point n j:=by unfold point;rw [even_vertex]
  by_cases eq:(p:ℝ)/q=point (n+1) m
  · left;unfold reversedChild;split
    · exact ⟨m,by simp [m],eq⟩
    · exact ⟨m,by simp [m],eq⟩
  · right
    unfold reversedChild at child ⊢
    split <;> rename_i dir
    · rw [if_pos dir] at child
      exact ⟨(even_ i).symm ▸ inside.1,(sides.1 child.2).lt_of_ne eq⟩
    · rw [if_neg dir] at child
      have evenR:point (n+1) (2*i+1+1)=point n (i+1):=by rw [show 2*i+1+1=2*(i+1) by omega,even_]
      exact ⟨(sides.2 child.1).lt_of_ne (Ne.symm eq),evenR.symm ▸ inside.2⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- DescendingApproximationLaw
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem approximant_occurs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (path:∀ k:ℕ,x∈descentCell n i k) {p q:ℕ} (qp:0<q)
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1))) (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    ∃ k j:ℕ,j∈({descent n i k,descent n i k+1}:Finset ℕ) ∧ (p:ℝ)/q=point (n+k) j := by
  by_contra! none
  let I:=fun k:ℕ=>Ioo (point (n+k) (descent n i k)) (point (n+k) (descent n i k+1))
  have keep (k:ℕ):(p:ℝ)/q∈I k:=by
    induction k with
    | zero=>exact inside
    | succ k ih=>
      rcases keep_approximant_child hf (descent_reversed rev k) qp (path (k+1)) ih approx with end_|h
      · obtain ⟨j,mem,eq⟩:=end_
        exact False.elim (none (k+1) j mem eq)
      · exact h
  let k:=q+2^q
  let j:=descent n i k
  let b:=(vertex (n+k) j).2
  have w:reversedEdge (n+k) j:=descent_reversed rev k
  have sum:=rational_interior_sum w.1 qp (keep k)
  have bq:b≤q:=(Nat.le_add_right _ _).trans sum
  have h:n+k+2 < b+2^b:=(arithmetic_height w).1
  have P:2^b≤2^q:=Nat.pow_le_pow_right (by decide) bq
  dsimp[k] at h;omega
theorem inward_approximant {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (fx:f x=x) (path:∀ k:ℕ,x∈descentCell n i k) {p q:ℕ} (qp:0<q)
    (inside:(p:ℝ)/q∈Ioo (point n i) (point n (i+1))) (approx:(q:ℝ)^2*|x-(p:ℝ)/q|≤1):
    let r:=(p:ℝ)/q
    (r<f r ∧ f r<x) ∨ (x<f r ∧ f r<r) := by
  obtain ⟨k,j,mem,eq⟩:=approximant_occurs hf rev path qp inside approx
  obtain ⟨a,b,c,d⟩:=endpoint_toward hf fx (descent_reversed rev k) (path k)
  dsimp only;rw [eq]
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨c,d⟩
theorem good_approximants_eventually_inside {x a b:ℝ} (inside:x∈Ioo a b):
    ∃ Q:ℕ,∀ p q:ℕ,Q < q → (q:ℝ)^2*|x-(p:ℝ)/q|≤1 → (p:ℝ)/q∈Ioo a b := by
  let ε:=min (x-a) (b-x)
  have ep:0<ε:=lt_min (sub_pos.mpr inside.1) (sub_pos.mpr inside.2)
  obtain ⟨Q,large⟩:=exists_nat_gt (1/ε)
  refine ⟨Q,?_⟩
  intro p q tall close
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have qt:(Q:ℝ)<q:=by exact_mod_cast tall
  have one:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have e:1<(q:ℝ)*ε:=(div_lt_iff₀ ep).mp (large.trans qt)
  have small:= (le_div_iff₀ (sq_pos_of_pos qp)).mpr (by linarith only [close] : |x-(p:ℝ)/q| * (q:ℝ)^2≤1)
  have sq: (q:ℝ)≤(q:ℝ)^2:=by nlinarith only [mul_le_mul_of_nonneg_left one qp.le]
  have smaller:1/(q:ℝ)^2≤1/(q:ℝ):=one_div_le_one_div_of_le qp sq
  have eps:1/(q:ℝ)<ε:=(div_lt_iff₀ qp).mpr (by linarith only [e])
  have near:=abs_lt.mp (small.trans_lt (smaller.trans_lt eps))
  have l:ε≤x-a:=min_le_left ..;have r:ε≤b-x:=min_le_right ..
  constructor <;> linarith only [near.1,near.2,l,r]
theorem descending_approximation_law {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i):
    ∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∀ k:ℕ,x∈descentCell n i k) ∧
      ∃ Q:ℕ,∀ p q:ℕ,Q < q → (q:ℝ)^2*|x-(p:ℝ)/q|≤1 →
        let r:=(p:ℝ)/q;(r<f r ∧ f r<x) ∨ (x<f r ∧ f r<r) := by
  obtain ⟨x,⟨fixed,path⟩,_⟩:=descending_fixed hf rev
  obtain ⟨inside,seed,_⟩:=reversed_cell_images hf rev (path 0)
  obtain ⟨Q,good⟩:=good_approximants_eventually_inside inside
  exact ⟨x,seed,fixed,path,Q,fun p q large close=>inward_approximant hf rev fixed path (by omega) (good p q large close) close⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- OneSidedFareyApproximants
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem nondyadic_late_bit {x:ℝ} (xp:0≤x) (nd:Nondyadic x) (N:ℕ) (dir:Bool):
    ∃ k≥N,bit x k=dir := by
  by_contra! absent
  let side:=!dir
  let j:=sideIndex (address x N) side
  let δ:=|x-(j:ℝ)/2^N|
  have pos:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (nd N j))
  obtain ⟨k,large⟩:=pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  have same (a:ℕ) : bit x (N+a)=side:=by
    have no:=absent (N+a) (by omega)
    cases dir <;> simpa [side] using no
  have eq:=constant_word xp side N k (fun a _=>same a)
  have near:=MinkowskiSeparation.MixedGrowth.near_edge xp (N+k) side
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at near
  change |x-(2^k*(j:ℝ))/((2:ℝ)^N*2^k)|≤_ at near
  have cancel:(2:ℝ)^k*j/(2^N*2^k)=j/(2:ℝ)^N:=by field_simp
  rw [cancel] at near
  change δ≤_ at near
  have A:1<(2:ℝ)^k*δ:=(div_lt_iff₀ pos).mp large
  have B:= (le_div_iff₀ (show 0<(2:ℝ)^N*2^k by positivity)).mp near
  have power:1≤(2:ℝ)^N:=one_le_pow₀ (by norm_num)
  nlinarith only [A,B,mul_nonneg (sub_nonneg.mpr power) (mul_pos (show 0<(2:ℝ)^k by positivity) pos).le]
theorem eventual_height_of_late_bits (s:ℕ→Bool) (late:∀ N dir,∃ k≥N,s k=dir) (Q:ℕ):
    ∃ N:ℕ,∀ k≥N,Q < height s k:=by
  let a:=2*(Q+1)
  obtain ⟨i,ai,l⟩:=late a false
  obtain ⟨j,aj,r⟩:=late a true
  let N:=max i j+1
  have both:Mixed s a N:=by
    intro dir;cases dir
    · exact ⟨i,ai,by dsimp[N];omega,l⟩
    · exact ⟨j,aj,by dsimp[N];omega,r⟩
  have sum:=sum_growth s 0 a
  simp only [Nat.zero_add,show height s 0=1 by rfl,show pair s 0=(1,1) by rfl,Nat.mul_one] at sum
  have H:=mixed_height both
  have strong:Q < height s N:=by dsimp[a] at sum H;omega
  exact ⟨N,fun k tall=>strong.trans_le (height_mono s tall)⟩
theorem matched_endpoint_approx {x y:ℝ} (unit:y∈Ico (0:ℝ) 1)
    (all_:∀ n,let i:=address y n;i < 2^n ∧ point n i < x ∧ x < point n (i+1)) (n:ℕ):
    let i:=address y (n+1)
    let j:=if bit y n then i+1 else i
    let v:=vertex (n+1) j
    v.1.Coprime v.2 ∧ (v.2:ℝ)^2*|x-point (n+1) j| < 1 ∧
      (if bit y n then x < point (n+1) j else point (n+1) j < x) := by
  let m:=n+1;let i:=address y m
  obtain ⟨fit,L,R⟩:=all_ m
  have det:=coprime_endpoints (oriented m i fit)
  have W:=width m i fit
  let b:ℝ:=(vertex m i).2;let d:ℝ:=(vertex m (i+1)).2
  have bp:0<b:=by dsimp[b];exact_mod_cast positive m i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive m (i+1)
  have span:(point m (i+1)-point m i)*(b*d)=1:=(eq_div_iff (mul_pos bp dp).ne').mp W
  have order:=address_succ unit.1 n
  cases dir:bit y n
  · rw [dir] at order
    simp only [Bool.false_eq_true,if_false,Nat.add_zero] at order ⊢
    have bd:b≤d:=by
      change ((mesh (n+1) (address y (n+1))).b:ℝ)≤(mesh (n+1) (address y (n+1))).d
      rw [order,mesh_left];simp [Box.left]
    have gap:0<x-point m i:=sub_pos.mpr L
    have sq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bd bp.le) gap.le
    have rest:=mul_pos (sub_pos.mpr R) (mul_pos bp dp)
    refine ⟨det.1,?_,L⟩
    change b^2*|x-point m i| < 1
    rw [abs_of_pos gap];nlinarith only [span,sq,rest]
  · rw [dir] at order
    simp only [Bool.true_eq,if_true] at order ⊢
    have db:d≤b:=by
      change ((mesh (n+1) (address y (n+1))).d:ℝ)≤(mesh (n+1) (address y (n+1))).b
      rw [order,mesh_right];simp [Box.right]
    have gap:0<point m (i+1)-x:=sub_pos.mpr R
    have sq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left db dp.le) gap.le
    have rest:=mul_pos (sub_pos.mpr L) (mul_pos bp dp)
    refine ⟨det.2,?_,R⟩
    change d^2*|x-point m (i+1)| < 1
    rw [abs_of_neg (sub_neg.mpr R)];nlinarith only [span,sq,rest]
end MinkowskiSeparation.MixedGrowth.Chords

-- IrrationalFareyNeighbors
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem irrational_neighbors {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (domain:x∈Icc (0:ℝ) 1) (irr:Irrational x) (Q:ℕ) (dir:Bool):
    ∃ p q:ℕ,Q < q ∧ p.Coprime q ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
      (if dir then x < (p:ℝ)/q else (p:ℝ)/q < x) := by
  let y:=f x
  have different (n j:ℕ):x≠point n j:=by
    intro eq;apply irr
    refine ⟨((vertex n j).1:ℚ)/(vertex n j).2,?_⟩
    rw [eq];push_cast;rfl
  have nd:Nondyadic y:=fun n j h=>different n j (Orbit.dyadic_fiber hf domain _ _ h)
  obtain ⟨i,fit,_,_,low,high⟩:=locate hf domain 0
  have i0:i=0:=by simpa using fit
  rw [i0] at low high
  have yp:0≤y:=by simpa [y] using low
  have top:y≤1:=by simpa [y] using high
  have yu:y<1:=top.lt_of_ne (by simpa using nd 0 1)
  have all_ (n:ℕ):let i:=address y n;i<2^n ∧ point n i < x ∧ x < point n (i+1):=by
    obtain ⟨sz,L,R⟩:=located_address hf domain yp nd n
    let i:=address y n
    have B:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
    have D:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
    have l:point n i≤x:=(div_le_iff₀ B).mpr L
    have r:x≤point n (i+1):=(le_div_iff₀ D).mpr R
    exact ⟨sz,l.lt_of_ne (different n i).symm,r.lt_of_ne (different n (i+1))⟩
  obtain ⟨N,size⟩:=eventual_height_of_late_bits (bit y) (nondyadic_late_bit yp nd) Q
  obtain ⟨n,late,digit⟩:=nondyadic_late_bit yp nd N dir
  let i:=address y (n+1)
  let j:=if dir then i+1 else i
  have hit:=matched_endpoint_approx (x:=x) (y:=y) ⟨yp,yu⟩ all_ n
  rw [digit] at hit
  obtain ⟨cop,near,side⟩:=hit
  have h:=size (n+1) (by omega)
  unfold height at h;rw [pair_address yp yu] at h
  change Q < min (vertex (n+1) i).2 (vertex (n+1) (i+1)).2 at h
  have large:Q < (vertex (n+1) j).2:=by
    cases dir
    · exact h.trans_le (min_le_left ..)
    · exact h.trans_le (min_le_right ..)
  exact ⟨_,_,large,cop,near,side⟩
theorem neighbors_near {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a b:ℝ}
    (domain:x∈Icc (0:ℝ) 1) (irr:Irrational x) (loc:x∈Ioo a b) (Q:ℕ) (dir:Bool):
    ∃ p q:ℕ,Q < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo a b ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
      (if dir then x < (p:ℝ)/q else (p:ℝ)/q < x) := by
  obtain ⟨T,stay⟩:=good_approximants_eventually_inside loc
  obtain ⟨p,q,large,cop,small,side⟩:=irrational_neighbors hf domain irr (max Q T) dir
  exact ⟨p,q,by omega,cop,stay p q (by omega) small.le,small,side⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalForbiddenIntervals
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
noncomputable def forbiddenInterval (f:ℝ→ℝ) (p q:ℕ) : Set ℝ :=
  let r:=(p:ℝ)/q
  Ioo (r-1/(q:ℝ)^2) (r+1/(q:ℝ)^2) ∩
    (if r<f r then Iio (f r) else if f r<r then Ioi (f r) else univ)
theorem forbidden_close {f:ℝ→ℝ} {p q:ℕ} {x:ℝ} (qp:0<q) (hit:x∈forbiddenInterval f p q):
    (q:ℝ)^2*|x-(p:ℝ)/q|<1:=by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  obtain ⟨⟨l,r⟩,_⟩:=hit
  have close:|x-(p:ℝ)/q|<1/(q:ℝ)^2:=abs_lt.mpr ⟨by linarith only [l],by linarith only [r]⟩
  linarith only [(lt_div_iff₀ (sq_pos_of_pos Q)).mp close]
theorem forbidden_of_bad_side {f:ℝ→ℝ} {p q:ℕ} {x:ℝ} (qp:0<q)
    (good:(q:ℝ)^2*|x-(p:ℝ)/q|<1)
    (bad:(x≤(p:ℝ)/q ∧ (p:ℝ)/q<f ((p:ℝ)/q)) ∨ ((p:ℝ)/q≤x ∧ f ((p:ℝ)/q)<(p:ℝ)/q) ∨ f ((p:ℝ)/q)=(p:ℝ)/q):
    x∈forbiddenInterval f p q := by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have near:=abs_lt.mp ((lt_div_iff₀ (sq_pos_of_pos Q)).mpr (by linarith only [good] : |x-(p:ℝ)/q| * (q:ℝ)^2<1))
  refine ⟨⟨by linarith only [near.1],by linarith only [near.2]⟩,?_⟩
  rcases bad with ⟨l,r⟩|⟨l,r⟩|same
  · rw [if_pos r];exact l.trans_lt r
  · rw [if_neg (not_lt_of_ge r.le),if_pos r];exact r.trans_le l
  · simp [same]
theorem center_forbidden {f:ℝ→ℝ} (p q:ℕ) (qp:0<q): (p:ℝ)/q∈forbiddenInterval f p q := by
  apply forbidden_of_bad_side qp (by simp)
  rcases lt_trichotomy ((p:ℝ)/q) (f ((p:ℝ)/q)) with a|b|c
  · exact Or.inl ⟨le_rfl,a⟩
  · exact Or.inr (Or.inr b.symm)
  · exact Or.inr (Or.inl ⟨le_rfl,c⟩)
theorem outside_of_inward {f:ℝ→ℝ} {p q:ℕ} {x:ℝ}
    (inward:let r:=(p:ℝ)/q;(r<f r ∧ f r<x) ∨ (x<f r ∧ f r<r)):
    x∉forbiddenInterval f p q := by
  rintro ⟨_,bad⟩
  rcases inward with ⟨a,b⟩|⟨a,b⟩
  · rw [if_pos a] at bad;exact (not_lt_of_ge b.le) bad
  · rw [if_neg (not_lt_of_ge b.le),if_pos b] at bad;exact (not_lt_of_ge a.le) bad
theorem rational_center_large {f:ℝ→ℝ} {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (rat:¬Irrational x) (Q:ℕ):
    ∃ p q:ℕ,Q < q ∧ p≤q ∧ x∈forbiddenInterval f p q := by
  obtain ⟨u,eq⟩:=Classical.not_not.mp rat
  have nonneg:0≤u:=by exact_mod_cast (eq ▸ unit.1 : (0:ℝ)≤u)
  have zp:=Rat.num_nonneg.mpr nonneg
  let a:=u.num.toNat
  let b:=u.den
  have bp:0<b:=u.pos
  have xeq:x=(a:ℝ)/b:=by
    have ca:(u.num.toNat:ℝ)=(u.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg zp)
    rw [←eq,Rat.cast_def];dsimp[a,b];rw [ca]
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have ab:a≤b:=by exact_mod_cast (div_le_one B).mp (xeq ▸ unit.2)
  let t:=Q+1
  have qp:Q < b*t:=(show Q<t by dsimp[t];omega).trans_le (Nat.le_mul_of_pos_left _ bp)
  have same:x=((a*t:ℕ):ℝ)/(b*t:ℕ):=by
    rw [xeq];push_cast
    have tp:0<(t:ℝ):=by dsimp[t];positivity
    field_simp
  exact ⟨a*t,b*t,qp,Nat.mul_le_mul_right _ ab,same ▸ center_forbidden (a*t) (b*t) (by omega)⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- FiniteCoverReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def rationalCoverAt (f:ℝ→ℝ) (Q:ℕ):Prop:=
  ∀ x∈Icc (5/12:ℝ) (3/7),∃ p q:ℕ,Q < q ∧ p≤q ∧ x∈forbiddenInterval f p q
theorem reverse_of_uncovered {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ} {x:ℝ}
    (seed:x∈Icc (5/12:ℝ) (3/7)) (avoid:∀ p q:ℕ,Q < q → p≤q → x∉forbiddenInterval f p q):
    reversedRow := by
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have irr:Irrational x:=by
    by_contra rat
    obtain ⟨p,q,large,fit,hit⟩:=rational_center_large (f:=f) unit rat Q
    exact avoid p q large fit hit
  have noL:x≠5/12:=by intro eq;apply irr;exact ⟨(5/12:ℚ),by push_cast;exact eq.symm⟩
  have noR:x≠3/7:=by intro eq;apply irr;exact ⟨(3/7:ℚ),by push_cast;exact eq.symm⟩
  have in_:x∈Ioo (5/12:ℝ) (3/7):=⟨seed.1.lt_of_ne noL.symm,seed.2.lt_of_ne noR⟩
  obtain ⟨p,q,qbig,_,rseed,small,left⟩:=neighbors_near hf unit irr in_ Q false
  obtain ⟨a,b,bbig,_,sseed,tiny,right⟩:=neighbors_near hf unit irr in_ Q true
  have pq (p q:ℕ) (big:Q < q) (r:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)):p≤q:=by
    have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    exact_mod_cast (div_le_one qp).mp (r.2.le.trans (by norm_num))
  change (p:ℝ)/q < x at left
  change x < (a:ℝ)/b at right
  have pos:(p:ℝ)/q < f ((p:ℝ)/q):=by
    by_contra! le
    apply avoid p q qbig (pq p q qbig rseed)
    apply forbidden_of_bad_side (by omega) small
    rcases le.lt_or_eq with h|h
    · exact Or.inr (Or.inl ⟨left.le,h⟩)
    · exact Or.inr (Or.inr h)
  have neg:f ((a:ℝ)/b) < (a:ℝ)/b:=by
    by_contra! le
    apply avoid a b bbig (pq a b bbig sseed)
    apply forbidden_of_bad_side (by omega) tiny
    rcases le.lt_or_eq with h|h
    · exact Or.inl ⟨right.le,h⟩
    · exact Or.inr (Or.inr h.symm)
  exact (row_iff_graph hf).mpr ⟨_,_,rseed.1,left.trans right,sseed.2,pos,neg⟩
theorem no_reverse_iff_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬reversedRow ↔ ∀ Q:ℕ,rationalCoverAt f Q := by
  constructor
  · intro no Q x seed
    by_contra! avoid
    exact no (reverse_of_uncovered hf seed avoid)
  · rintro covers rev
    obtain ⟨n,i,w⟩:=integer_row_adjacent.mp rev
    obtain ⟨x,seed,_,_,Q,law⟩:=descending_approximation_law hf w
    obtain ⟨p,q,large,_,hit⟩:=covers Q x ⟨seed.1.le,seed.2.le⟩
    have small:=forbidden_close (by omega : 0<q) hit
    exact outside_of_inward (law p q large small.le) hit
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
namespace CoverRows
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
end CoverRows
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R4.H3 := by
  intro f hf
  change (∀ Q:ℕ,rationalCoverAt f Q) ↔ ∀ n i:ℕ,¬CoverRows.E n i
  simp only [CoverRows.eq_edge,←no_reverse_iff_covers hf,integer_row_adjacent,not_exists]
