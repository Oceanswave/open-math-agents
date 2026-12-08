import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H1_R1
/-! Farey and dyadic certificates for two consecutive displacements. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.Projects
end MinkowskiSeparation.Projects
namespace MinkowskiSeparation.Bisection.GlobalReturn
end MinkowskiSeparation.Bisection.GlobalReturn
namespace MinkowskiSeparation.Bisection.Fourfold
end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple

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
end MinkowskiLocalSlopes.Mesh.Orbit

-- SeparationMesh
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
end MinkowskiSeparation

-- RationalOrbit
open private OMA.R_oeis_a048820_R1.right_branch from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
/-- Integer numerator and binary denominator exponent of the image of p/q. -/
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

-- OrbitDenominators
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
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
theorem denominator_growth {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k t u : ℕ} (odd : k%2=1)
    (fit : k≤2^m) (given : f ((k:ℝ)/2^m)=(u:ℝ)/2^t) :
    2^m≤Nat.fib (t+2) := by
  have pos : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one pos).mpr (by exact_mod_cast fit)⟩
  have eq:=dyadic_fiber hf mem t u given
  have vpos : (0:ℝ)<(vertex t u).2 := by exact_mod_cast positive t u
  have cross:=(div_eq_div_iff pos.ne' vpos.ne').mp eq
  have nc : k*(vertex t u).2=(vertex t u).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left m
  have dv : 2^m∣k*(vertex t u).2 := nc ▸ dvd_mul_left _ _
  exact (Nat.le_of_dvd (positive t u) (cop.dvd_of_dvd_mul_left dv)).trans (fib_mesh t u).1
theorem proper_code {p q : ℕ} (hp : 0<p) (lt : p<q) :
    (question p q).1%2=1 ∧ 0<(question p q).2 ∧ (question p q).1<2^(question p q).2 := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question.eq_def p q]
    simp only [if_neg hp.ne',if_neg (not_le.mpr lt)]
    split
    · rename_i low
      rcases lt_or_eq_of_le low with strict|edge
      · obtain ⟨odd,pos,fit⟩:=ih (q-p) (by omega) hp (by omega)
        dsimp only
        rw [pow_succ];omega
      · have same : q-p=p := by omega
        rw [same,question.eq_def p p]
        simp [hp.ne']
    · rename_i high
      obtain ⟨odd,pos,fit⟩:=ih p lt (show 0<2*p-q by omega) (by omega)
      let n:=(question (2*p-q) p).2
      have even : 2^n%2=0 := by
        have pos' : 0<n := pos
        obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero pos'.ne'
        rw [hj,pow_succ];omega
      dsimp only
      change (2^n+_)%2=1 ∧ 0<n+1 ∧ 2^n+_<2^(n+1)
      rw [pow_succ]
      dsimp [n] at even ⊢
      omega
end MinkowskiLocalSlopes.Mesh.Orbit

-- CenterGrowth
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2
end MinkowskiLocalSlopes.Mesh

-- DyadicFanCoordinates
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
def fanNeighbor (v w:Frac) (t:ℕ):Frac:=(v.1+t*w.1,v.2+t*w.2)
theorem fan_vertices (n i t:ℕ):let j:=2^t*(i+1)
    vertex (n+t) (j-1)=fanNeighbor (vertex n i) (vertex n (i+1)) t ∧
    vertex (n+t) j=vertex n (i+1) ∧
    vertex (n+t) (j+1)=fanNeighbor (vertex n (i+2)) (vertex n (i+1)) t:=by
  induction t with
  | zero=>simp [fanNeighbor]
  | succ t ih=>
    let j:=2^t*(i+1)
    obtain ⟨l,c,r⟩:=ih
    have jp:0 < j:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have id:2^(t+1)*(i+1)=2*j:=by dsimp [j];rw [pow_succ];ring
    change vertex (n+t) (j-1)=_ at l
    change vertex (n+t) j=_ at c
    change vertex (n+t) (j+1)=_ at r
    dsimp only
    rw [id,←Nat.add_assoc,show 2*j-1=2*(j-1)+1 by omega,odd_vertex,even_vertex,odd_vertex,
      show j-1+1=j by omega,l,c,r]
    simp [add,fanNeighbor,Nat.succ_mul] <;> omega
theorem before_mesh_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {m j:ℕ} (fit:j≤2^m):f x<(j:ℝ)/2^m ↔ x<point m j:=by
  obtain ⟨dom,value⟩:=mesh_value hf fit
  constructor
  · intro h;by_contra! no
    have le:=Orbit.increasing hf dom unit no
    linarith only [value,h,le]
  · intro h
    have le:=(Orbit.increasing hf unit dom h.le).trans_eq value
    exact lt_of_le_of_ne le (fun eq=>h.ne (Orbit.dyadic_fiber hf unit m j eq))
theorem after_mesh_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {m j:ℕ} (fit:j≤2^m):(j:ℝ)/2^m<f x ↔ point m j<x:=by
  obtain ⟨dom,value⟩:=mesh_value hf fit
  constructor
  · intro h;by_contra! no
    have le:=Orbit.increasing hf unit dom no
    linarith only [value,h,le]
  · intro h
    have le:=value ▸ Orbit.increasing hf dom unit h.le
    exact lt_of_le_of_ne le (fun eq=>h.ne (Orbit.dyadic_fiber hf unit m j eq.symm).symm)
theorem dyadic_fan_gap_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (inside:i+1<2^n) (t:ℕ):
    let p:=i+1
    let Q:ℕ:=2^n
    let r:ℝ:=(p:ℝ)/(Q:ℝ)
    let v:=vertex n p
    let l:=fanNeighbor (vertex n i) v t
    let u:=fanNeighbor (vertex n (i+2)) v t
    |f r-r|<1/(2:ℝ)^(n+t) ↔ l.1*Q<p*l.2 ∧ p*u.2<u.1*Q:=by
  let p:=i+1
  let Q:ℕ:=2^n
  let m:=n+t
  let j:=2^t*p
  let r:ℝ:=(p:ℝ)/(Q:ℝ)
  have Qp:0<(Q:ℝ):=by dsimp [Q];positivity
  have P:0 < (2:ℝ)^m:=by positivity
  have jp:0 < j:=Nat.mul_pos (Nat.two_pow_pos _) (by dsimp [p];omega)
  have jfit:j+1≤2^m:=by
    have cap:=Nat.mul_le_mul_left (2^t) (show p+1≤2^n from inside)
    change 2^t*p+1≤2^(n+t)
    rw [pow_add 2 n t,Nat.mul_comm (2^n)]
    rw [Nat.mul_add,Nat.mul_one] at cap
    have T:=Nat.two_pow_pos t
    omega
  have unit:r∈Icc (0:ℝ) 1:=⟨by dsimp [r];positivity,(div_le_one Qp).mpr (by exact_mod_cast inside.le)⟩
  have center:(j:ℝ)/2^m=r:=by
    change ((2^t*p:ℕ):ℝ)/2^(n+t)=(p:ℝ)/(2^n:ℕ)
    push_cast;rw [pow_add (2:ℝ) n t];field_simp
  have lo:((j-1:ℕ):ℝ)/2^m=r-1/2^m:=by rw [←center,Nat.cast_sub jp,Nat.cast_one,sub_div]
  have hi:((j+1:ℕ):ℝ)/2^m=r+1/2^m:=by rw [←center,Nat.cast_add,Nat.cast_one,add_div]
  obtain ⟨vl,_,vr⟩:=fan_vertices n i t
  change vertex m (j-1)=_ at vl
  change vertex m (j+1)=_ at vr
  have Lp:0<((vertex m (j-1)).2:ℝ):=by exact_mod_cast positive m (j-1)
  have Rp:0<((vertex m (j+1)).2:ℝ):=by exact_mod_cast positive m (j+1)
  have hg:|f r-r|<1/(2:ℝ)^m ↔ ((j-1:ℕ):ℝ)/2^m<f r ∧ f r<((j+1:ℕ):ℝ)/2^m:=by
    rw [abs_lt,lo,hi];constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  change |f r-r|<1/(2:ℝ)^m ↔ _
  rw [hg,after_mesh_iff hf unit (show j-1≤2^m by omega),before_mesh_iff hf unit jfit]
  unfold point
  rw [div_lt_div_iff₀ Lp Qp,div_lt_div_iff₀ Qp Rp,vl,vr]
  exact_mod_cast Iff.rfl
end MinkowskiSeparation.MixedGrowth

-- SignedDyadicFans
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
def fanResidual (n i:ℕ):ℤ:=(i+1:ℕ)*(den n (i+1):ℤ)-(2:ℤ)^n*(vertex n (i+1)).1
theorem signed_strip {a b u v c d j Q t:ℤ} (vp:0<v) (left:b*u-a*v=1) (right:v*c-u*d=1):
    (a+t*u)*Q<j*(b+t*v) ∧ j*(d+t*v)<(c+t*u)*Q ↔
    -Q<(b+t*v)*(j*v-Q*u) ∧ (d+t*v)*(j*v-Q*u)<Q:=by
  have l:(j*(b+t*v)-(a+t*u)*Q)*v=Q+(b+t*v)*(j*v-Q*u):=by nlinarith only [congrArg (fun x:ℤ=>Q*x) left]
  have r:((c+t*u)*Q-j*(d+t*v))*v=Q-(d+t*v)*(j*v-Q*u):=by nlinarith only [congrArg (fun x:ℤ=>Q*x) right]
  constructor
  · rintro ⟨lo,hi⟩
    have A:=mul_pos (sub_pos.mpr lo) vp
    have B:=mul_pos (sub_pos.mpr hi) vp
    rw [l] at A;rw [r] at B;omega
  · rintro ⟨lo,hi⟩
    have A:0<(j*(b+t*v)-(a+t*u)*Q)*v:=by rw [l];omega
    have B:0<((c+t*u)*Q-j*(d+t*v))*v:=by rw [r];omega
    exact ⟨sub_pos.mp (pos_of_mul_pos_left A vp.le),sub_pos.mp (pos_of_mul_pos_left B vp.le)⟩
end MinkowskiSeparation.MixedGrowth

-- FiniteDyadicStepCensus
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
noncomputable def normalizedStep (f : ℝ → ℝ) (n j : ℕ) : ℝ := (2:ℝ)^n*|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|
end MinkowskiSeparation.CenterGrowth

-- SevenDigitGapCriterion
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
theorem signed_dyadic_gap_at {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ}
    (fit : i+1 < 2^n) (t : ℕ) :
    let y:=((i+1:ℕ):ℝ)/(2^n:ℕ)
    |f y-y| < 1/(2:ℝ)^(n+t) ↔
      -(2:ℤ)^n<(den n i+(t:ℤ)*den n (i+1))*fanResidual n i ∧
      (den n (i+2)+(t:ℤ)*den n (i+1))*fanResidual n i<(2:ℤ)^n := by
  let b:=vertex n i
  let v:=vertex n (i+1)
  let d:=vertex n (i+2)
  have L:(b.2:ℤ)*v.1-b.1*v.2=1:=by
    have h:(b.2:ℤ)*v.1=b.1*v.2+1:=by exact_mod_cast oriented n i (by omega)
    omega
  have R:(v.2:ℤ)*d.1-v.1*d.2=1:=by
    have h:(v.2:ℤ)*d.1=v.1*d.2+1:=by exact_mod_cast oriented n (i+1) fit
    omega
  have vp:0<(v.2:ℤ):=by exact_mod_cast positive n (i+1)
  have crit:=MinkowskiSeparation.MixedGrowth.signed_strip (j:=((i+1:ℕ):ℤ)) (Q:=(2:ℤ)^n) (t:=(t:ℤ)) vp L R
  let lower:=fanNeighbor b v t
  let upper:=fanNeighbor d v t
  dsimp only
  have key:=dyadic_fan_gap_at hf fit t
  dsimp only at key
  apply key.trans
  dsimp only [lower,upper,fanNeighbor,b,v,d]
  unfold fanResidual den
  dsimp only [b,v,d] at crit
  exact_mod_cast crit
end MinkowskiSeparation.MixedGrowth

-- FareyInterpolation
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh
/-- Coefficients of a rank in the Farey basis formed by its enclosing edge. -/
def coefficients : ℕ → ℕ → ℕ × ℕ
  | 0,j=>if j=0 then (1,0) else (0,1)
  | n+1,j=>if j%2=0 then coefficients n (j/2) else add (coefficients n (j/2)) (coefficients n (j/2+1))
theorem even_coeff (n j : ℕ) : coefficients (n+1) (2*j)=coefficients n j:=by simp [coefficients]
theorem odd_coeff (n j : ℕ) : coefficients (n+1) (2*j+1)=add (coefficients n j) (coefficients n (j+1)):=by
  have div : (2*j+1)/2=j:=by omega
  simp [coefficients,div,Nat.add_mod]
def combine (u v w : Frac) : Frac := (w.1*u.1+w.2*v.1,w.1*u.2+w.2*v.2)
theorem combine_add (u v w e : Frac) :
    combine u v (add w e)=add (combine u v w) (combine u v e) := by
  simp only [combine,add,Prod.mk.injEq];constructor <;> ring
theorem interpolate (n i k j : ℕ) (fit : j ≤ 2^k) :
    vertex (n+k) (2^k*i+j)=combine (vertex n i) (vertex n (i+1)) (coefficients k j) := by
  induction k generalizing j with
  | zero=>
    have h:j=0 ∨ j=1:=by simpa using (Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using fit : j≤1))
    rcases h with rfl|rfl <;> simp [coefficients,combine]
  | succ k ih=>
    let t:=j/2
    have cap:t≤2^k:=by dsimp [t];rw [pow_succ] at fit;omega
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have e:j=2*t:=by dsimp [t];omega
      have a:2^(k+1)*i+j=2*(2^k*i+t):=by rw [e,pow_succ];ring
      rw [a,show n+(k+1)=n+k+1 by omega,even_vertex,ih t cap,e,even_coeff]
    · have e:j=2*t+1:=by dsimp [t];omega
      have b:t+1≤2^k:=by rw [e,pow_succ] at fit;omega
      have a:2^(k+1)*i+j=2*(2^k*i+t)+1:=by rw [e,pow_succ];ring
      rw [a,show n+(k+1)=n+k+1 by omega,odd_vertex,ih t cap,
        show 2^k*i+t+1=2^k*i+(t+1) by omega,ih (t+1) b,e,odd_coeff,combine_add]
theorem coeff_root (k j : ℕ) (fit : j ≤ 2^k) :
    (vertex k j).1=(coefficients k j).2 ∧ (vertex k j).2=(coefficients k j).1+(coefficients k j).2 := by
  have e:=interpolate 0 0 k j fit
  simpa [vertex,combine] using (show (vertex (0+k) (2^k*0+j)).1=
      (combine (vertex 0 0) (vertex 0 (0+1)) (coefficients k j)).1 ∧
      (vertex (0+k) (2^k*0+j)).2=(combine (vertex 0 0) (vertex 0 (0+1)) (coefficients k j)).2 from
      ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)
end MinkowskiSeparation.Stern

-- NearRankDeterminant
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem coprime_vertex (n i : ℕ) (fit : i < 2^n) : (vertex n i).2.Coprime (vertex n i).1 := by
  let a:=(vertex n i).1
  let b:=(vertex n i).2
  let c:=(vertex n (i+1)).1
  let d:=(vertex n (i+1)).2
  let g:=b.gcd a
  have eq:b*c=a*d+1:=oriented n i fit
  have one:g ∣ 1:=(Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b a) d)).mp
    (eq ▸ (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b a) c))
  exact Nat.eq_one_of_dvd_one one
theorem exact_preimage_vertex {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {p q N J : ℕ} (qp : 0 < q) (fit : p ≤ q) (cop : q.Coprime p) (sz : J < 2^N)
    (val : f ((p:ℝ)/q)=(J:ℝ)/2^N) : vertex N J=(p,q) := by
  have qr : (0:ℝ) < q:=by exact_mod_cast qp
  have br : 0 < ((vertex N J).2:ℝ):=by exact_mod_cast positive N J
  have unit : (p:ℝ)/q∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one qr).mpr (by exact_mod_cast fit)⟩
  have e:=(div_eq_div_iff qr.ne' br.ne').mp (Orbit.dyadic_fiber hf unit N J val)
  have cross:p*(vertex N J).2=(vertex N J).1*q:=by exact_mod_cast e
  have bq : (vertex N J).2 ∣ q:=(coprime_vertex N J sz).dvd_of_dvd_mul_left
    (cross ▸ (dvd_mul_left _ _))
  have qb : q ∣ (vertex N J).2:=cop.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left _ _)
  have same : (vertex N J).2=q:=Nat.dvd_antisymm bq qb
  rw [same] at cross
  exact Prod.ext ((Nat.mul_right_cancel qp cross).symm) same
end MinkowskiSeparation.Stern

-- FibonacciNumeratorBudget
namespace MinkowskiSeparation.Stern
theorem fib_seven (m : ℕ) (hm : 3 ≤ m) : Nat.fib (m+7) ≤ 30*Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | h m ih=>
    by_cases small:m≤4
    · interval_cases m <;> decide
    · obtain ⟨r,e⟩ : ∃ r,m=r+2:=⟨m-2,by omega⟩
      subst m
      have a:=ih r (by omega) (by omega)
      have b:=ih (r+1) (by omega) (by omega)
      rw [show r+2+7=(r+7)+2 by omega,Nat.fib_add_two (n:=r+7),Nat.fib_add_two (n:=r),
        show r+7+1=r+1+7 by omega]
      omega
theorem two_fifths_grid (n : ℕ) (late : 6 ≤ n) : Nat.fib (n+2*n/5+2)<2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases small:n≤10
    · interval_cases n <;> decide +kernel
    · let m:=n-5
      have eq:n=m+5:=by dsimp[m];omega
      have cap:=ih m (by omega) (by omega)
      have idx:(m+5)+2*(m+5)/5+2=(m+2*m/5+2)+7:=by omega
      have grow:=fib_seven (m+2*m/5+2) (by omega)
      rw [eq,idx,pow_add]
      have le:30*Nat.fib (m+2*m/5+2) ≤ 32*Nat.fib (m+2*m/5+2):=by omega
      exact (grow.trans le).trans_lt (by simpa only [show (2:ℕ)^5=32 by decide,Nat.mul_comm 32] using Nat.mul_lt_mul_of_pos_left cap (by decide : 0<32))
end MinkowskiSeparation.Stern

-- SharpDyadicEscape
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem dyadic_image_code {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (n j t k : ℕ) (fit : j ≤ 2^n) (code : Orbit.question j (2^n)=(k,t)) :
    f ((j:ℝ)/2^n)=(k:ℝ)/2^t := by
  have val:=Orbit.question_eq hf j (2^n) (Nat.two_pow_pos n) fit
  rw [code] at val
  simpa only [Orbit.dyad,Nat.cast_pow,Nat.cast_ofNat] using val
end MinkowskiSeparation.CenterGrowth

-- DyadicNumeratorGap
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
def rankDistance (p q : ℕ) : ℕ:=(p-q)+(q-p)
def displacementNumerator (n j : ℕ) : ℕ:=
  let v:=Orbit.question j (2^n)
  rankDistance v.1 (2^(v.2-n)*j)
end MinkowskiSeparation.Stern

-- AllDyadicNumerators
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
theorem all_numerator_code {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (early : 2≤n) (jp : 0<j) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    n < v.2 ∧ v.1%2=1 ∧ v.1 < 2^v.2 ∧
    normalizedStep f n j=(displacementNumerator n j:ℝ)/(2:ℝ)^(v.2-n) := by
  let v:=Orbit.question j (2^n)
  have val:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  have count:=Orbit.denominator_growth hf odd js.le val
  have fib : Nat.fib (n+2)<2^n:=by
    by_cases h:6≤n
    · exact (Nat.fib_mono (show n+2≤n+2*n/5+2 by omega)).trans_lt (two_fifths_grid n h)
    · interval_cases n <;> decide
  have big:n<v.2:=by
    by_contra! small
    exact (not_lt_of_ge count) ((Nat.fib_mono (show v.2+2≤n+2 by omega)).trans_lt fib)
  have proper:=Orbit.proper_code jp js
  refine ⟨big,proper.1,proper.2.2,?_⟩
  let t:=v.2-n
  have sum:v.2=n+t:=by dsimp[t];omega
  have Mp:0 < (2:ℝ)^n:=by positivity
  have Tp:0 < (2:ℝ)^t:=by positivity
  change (2:ℝ)^n*|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(rankDistance v.1 (2^t*j):ℝ)/2^t
  rw [val,sum,pow_add]
  have id:(2:ℝ)^n*((v.1:ℝ)/(2^n*2^t)-j/2^n)=((v.1:ℝ)-(2^t*j))/2^t:=by field_simp
  nth_rw 1 [←abs_of_pos Mp]
  rw [←abs_mul,id,abs_div,abs_of_pos Tp]
  congr 1
  unfold rankDistance
  by_cases h:2^t*j ≤ v.1
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg]
    · push_cast;rfl
    · exact sub_nonneg.mpr (by exact_mod_cast h)
  · have h':v.1 ≤ 2^t*j:=by omega
    rw [Nat.sub_eq_zero_of_le h',Nat.zero_add,Nat.cast_sub h',abs_of_nonpos]
    · push_cast;ring
    · exact sub_nonpos.mpr (by exact_mod_cast h')
theorem all_exact_displacement {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (odd : j%2=1)
    (early : 2≤n) (jp : 0<j) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/(2:ℝ)^v.2 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨long,_,_,val⟩:=all_numerator_code hf odd early jp js
  change n < v.2 at long
  let t:=v.2-n
  have e:v.2=n+t:=by dsimp[t];omega
  change (2:ℝ)^n*|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/(2:ℝ)^t at val
  change _=(displacementNumerator n j:ℝ)/(2:ℝ)^v.2
  rw [e,pow_add]
  apply (eq_div_iff (by positivity : (2:ℝ)^n*2^t≠0)).mpr
  have v':= (eq_div_iff (by positivity : (2:ℝ)^t≠0)).mp val
  linarith only [v']
end MinkowskiSeparation.Stern

-- SternRankNumerators
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh
def diatomic : ℕ → ℕ
  | 0=>0
  | 1=>1
  | d+2=>if (d+2)%2=0 then diatomic ((d+2)/2) else diatomic ((d+2)/2)+diatomic ((d+2)/2+1)
termination_by d=>d
decreasing_by all_goals omega
theorem diatomic_even (d : ℕ) : diatomic (2*d)=diatomic d := by
  cases d with
  | zero=>decide +kernel
  | succ d=>
    rw [show 2*(d+1)=2*d+2 by omega,diatomic]
    simp only [show (2*d+2)%2=0 by omega,if_true,show (2*d+2)/2=d+1 by omega]
theorem diatomic_odd (d : ℕ) : diatomic (2*d+1)=diatomic d+diatomic (d+1) := by
  cases d with
  | zero=>decide +kernel
  | succ d=>
    rw [show 2*(d+1)+1=(2*d+1)+2 by omega,diatomic]
    simp only [show ¬((2*d+1+2)%2=0) by omega,if_false,show (2*d+1+2)/2=d+1 by omega]
theorem coefficients_diatomic (k j : ℕ) (fit : j≤2^k) :
    coefficients k j=(diatomic (2^k-j),diatomic j) := by
  induction k generalizing j with
  | zero=>
    have h:j=0 ∨ j=1:=by simp only [pow_zero] at fit;omega
    rcases h with rfl|rfl <;> decide +kernel
  | succ k ih=>
    let t:=j/2
    have bound:t≤2^k:=by dsimp[t];rw [pow_succ] at fit;omega
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have id:j=2*t:=by dsimp[t];omega
      rw [id,even_coeff,ih t bound,pow_succ,show 2^k*2-2*t=2*(2^k-t) by omega,diatomic_even,diatomic_even]
    · have id:j=2*t+1:=by dsimp[t];omega
      have next:t+1≤2^k:=by rw [pow_succ,id] at fit;omega
      have reflected:2^k*2-(2*t+1)=2*(2^k-(t+1))+1:=by omega
      have idx:2^k-(t+1)+1=2^k-t:=by omega
      rw [id,odd_coeff,ih t bound,ih (t+1) next,pow_succ,reflected,diatomic_odd,diatomic_odd,idx]
      dsimp only [add];congr 1;omega
end MinkowskiSeparation.Stern

-- SternDisplacement
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
def sternResidual (n j : ℕ) : ℤ :=
  (j:ℤ)*diatomic (2^n-j)-((2^n-j:ℕ):ℤ)*diatomic j
theorem residual_closed_form (n j : ℕ) (fit : j≤2^n) :
    (j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1=sternResidual n j := by
  obtain ⟨a,b⟩:=coeff_root n j fit
  rw [coefficients_diatomic n j fit] at a b
  rw [a,b]
  dsimp only [sternResidual,Prod.fst,Prod.snd]
  rw [Nat.cast_sub fit]
  push_cast;ring
end MinkowskiSeparation.Stern

-- OrbitSternResidual
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
def signedNumerator (n j : ℕ) : ℤ :=
  let v:=Orbit.question j (2^n)
  (v.1:ℤ)-(2:ℤ)^(v.2-n)*j
theorem signed_abs (n j : ℕ) : |signedNumerator n j|=(displacementNumerator n j:ℤ) := by
  let v:=Orbit.question j (2^n)
  let b:=2^(v.2-n)*j
  have eq:signedNumerator n j=(v.1:ℤ)-(b:ℤ):=by dsimp[signedNumerator,v,b]
  rw [eq]
  change |(v.1:ℤ)-(b:ℤ)|=((v.1-b+(b-v.1):ℕ):ℤ)
  rcases le_total b v.1 with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
theorem image_row {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    vertex v.2 v.1=(j,2^n) := by
  let v:=Orbit.question j (2^n)
  obtain ⟨_,_,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  have eq:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  apply exact_preimage_vertex hf (Nat.two_pow_pos n) js.le ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left _) sz
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using eq
theorem image_residual {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    sternResidual v.2 v.1=(2:ℤ)^n*signedNumerator n j := by
  let v:=Orbit.question j (2^n)
  obtain ⟨more,_,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at more
  change v.1<2^v.2 at sz
  change sternResidual v.2 v.1=_
  rw [←residual_closed_form v.2 v.1 sz.le,image_row hf depth odd js]
  change (v.1:ℤ)*(2^n:ℕ)-(2:ℤ)^v.2*j=(2:ℤ)^n*((v.1:ℤ)-(2:ℤ)^(v.2-n)*j)
  have e : (2:ℤ)^v.2=2^n*2^(v.2-n):=by nth_rw 1 [show v.2=n+(v.2-n) by omega];exact pow_add _ _ _
  rw [e];push_cast;ring
end MinkowskiSeparation.Stern

-- OrbitReturnThreshold
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
def forwardDen (n j : ℕ) : ℕ :=
  let v:=Orbit.question j (2^n)
  if 0≤ signedNumerator n j then den v.2 (v.1+1) else den v.2 (v.1-1)
theorem one_sided_strip {A L R Z : ℤ} (ap : 0<A) (lp : 0≤L) (rp : 0≤R) :
    (-A<L*Z ∧ R*Z<A) ↔ (if 0≤Z then R else L)*|Z|<A := by
  by_cases s:0≤Z
  · rw [if_pos s,abs_of_nonneg s]
    exact and_iff_right ((neg_lt_zero.mpr ap).trans_le (mul_nonneg lp s))
  · have z:Z≤0:=by omega
    rw [if_neg s,abs_of_nonpos z,mul_neg]
    have bound:R*Z<A:=(mul_nonpos_of_nonneg_of_nonpos rp z).trans_lt ap
    omega
theorem next_level_bound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (k : ℕ) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔
      (forwardDen n j+k*2^n)*2^n*displacementNumerator n j<2^v.2 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨_,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change v.1%2=1 at po;change v.1<2^v.2 at sz
  have p:v.1-1+1=v.1:=by omega
  have p':v.1-1+2=v.1+1:=by omega
  have thresh:=signed_dyadic_gap_at hf (n:=v.2) (i:=v.1-1) (p ▸ sz) k
  dsimp only at thresh
  rw [p,p'] at thresh
  simp only [Nat.cast_pow,Nat.cast_ofNat] at thresh
  have q:den v.2 v.1=2^n:=congrArg Prod.snd (image_row hf depth odd js)
  have E:fanResidual v.2 (v.1-1)=sternResidual v.2 v.1:=by
    unfold fanResidual den;rw [p];exact residual_closed_form _ _ sz.le
  rw [q,E,image_residual hf depth odd js] at thresh
  let T:ℤ:=(2:ℤ)^n*signedNumerator n j
  have A:0<(2:ℤ)^v.2:=by positivity
  have Mpos:0<(2:ℤ)^n:=by positivity
  have L:0≤(den v.2 (v.1-1):ℤ)+k*(2^n:ℕ):=by positivity
  have R:0≤(den v.2 (v.1+1):ℤ)+k*(2^n:ℕ):=by positivity
  have ar:=one_sided_strip (Z:=T) A L R
  have side:0≤T ↔ 0≤ signedNumerator n j:=mul_nonneg_iff_of_pos_left Mpos
  simp only [side] at ar
  have ah:|T|=(2:ℤ)^n*displacementNumerator n j:=by dsimp[T];rw [abs_mul,abs_of_pos Mpos,signed_abs]
  rw [ah] at ar
  have sideeq:(if 0≤ signedNumerator n j then (den v.2 (v.1+1):ℤ)+k*(2^n:ℕ) else (den v.2 (v.1-1):ℤ)+k*(2^n:ℕ)) =
      (forwardDen n j:ℤ)+k*(2^n:ℕ):=by dsimp only [forwardDen];split <;> rfl
  rw [sideeq] at ar
  have g:=thresh.trans ar
  change normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔ _
  rw [normalizedStep,lt_div_iff₀ (by positivity)]
  rw [pow_add,lt_div_iff₀ (by positivity)] at g
  have rearr:(2:ℝ)^v.2*|f ((v.1:ℝ)/2^v.2)-(v.1:ℝ)/2^v.2| *2^k=
       |f ((v.1:ℝ)/2^v.2)-(v.1:ℝ)/2^v.2| *(2^v.2*2^k):=by ring
  rw [rearr,g,←mul_assoc]
  norm_cast
theorem scaled_return_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (k : ℕ) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔
      ((forwardDen n j:ℝ)+k*2^n)*normalizedStep f n j<1 := by
  let v:=Orbit.question j (2^n)
  have first:=all_exact_displacement hf odd depth (by omega) js
  change |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(displacementNumerator n j:ℝ)/2^v.2 at first
  have crit:=next_level_bound hf depth odd js k
  change normalizedStep f v.2 v.1<1/(2:ℝ)^k ↔ _ at crit ⊢
  rw [crit,normalizedStep,first]
  rw [←mul_assoc,mul_div_assoc',div_lt_one (by positivity)]
  norm_cast
end MinkowskiSeparation.Stern

-- DyadicParentDenominators
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
theorem parents {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    let l:=vertex v.2 (v.1-1)
    let r:=vertex v.2 (v.1+1)
    l.2+r.2=2^n ∧ l.2*j=l.1*2^n+1 ∧ 2^n*r.1=j*r.2+1 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨more,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at more;change v.1%2=1 at po;change v.1<2^v.2 at sz
  have mid:vertex v.2 v.1=(j,2^n):=image_row hf depth odd js
  have p:v.1-1+1=v.1:=by omega
  have l:=oriented v.2 (v.1-1) (by omega)
  have r:=oriented v.2 v.1 sz
  rw [p,mid] at l
  rw [mid] at r
  refine ⟨?_,l,r⟩
  change (vertex v.2 (v.1-1)).2+(vertex v.2 (v.1+1)).2=2^n
  let m:=v.2-1
  let i:=v.1/2
  have e:v.2=m+1:=by dsimp[m];omega
  have t:v.1=2*i+1:=by dsimp[i];omega
  have le_:v.1-1=2*i:=by omega
  have re_:v.1+1=2*(i+1):=by omega
  rw [e,t,odd_vertex] at mid
  rw [e,le_,re_,even_vertex,even_vertex]
  exact congrArg Prod.snd mid
end MinkowskiSeparation.Stern

-- BirthSuccessiveCriterion
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
theorem quadratic_gives_next {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n)
    (small : |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|≤1/((2:ℝ)^n)^2) :
    ∃ P N:ℕ, P%2=1 ∧ P<2^N ∧ f ((j:ℝ)/2^n)=(P:ℝ)/2^N ∧ |f ((P:ℝ)/2^N)-(P:ℝ)/2^N|<1/(2:ℝ)^N := by
  let v:=Orbit.question j (2^n)
  obtain ⟨_,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  have eq:=dyadic_image_code hf n j v.2 v.1 js.le rfl
  refine ⟨v.1,v.2,po,sz,eq,?_⟩
  obtain ⟨sum,_,_⟩:=parents hf depth odd js
  have l:=positive v.2 (v.1-1);have r:=positive v.2 (v.1+1)
  change den v.2 (v.1-1)+den v.2 (v.1+1)=2^n at sum
  change 0<den v.2 (v.1-1) at l;change 0<den v.2 (v.1+1) at r
  have d:forwardDen n j<2^n:=by
    change (if 0 ≤ signedNumerator n j then den v.2 (v.1+1) else den v.2 (v.1-1))<2^n
    split <;> omega
  have dr:(forwardDen n j:ℝ)<2^n:=by exact_mod_cast d
  have z:=scaled_return_iff hf depth odd js 0
  simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,add_zero] at z
  have pos:0<(2:ℝ)^n:=by positivity
  have s:normalizedStep f n j≤1/(2:ℝ)^n:=by
    unfold normalizedStep
    calc _ ≤ (2:ℝ)^n*(1/((2:ℝ)^n)^2):=mul_le_mul_of_nonneg_left small pos.le
         _ = _ :=by field_simp
  have sp:0≤(forwardDen n j:ℝ):=by positivity
  have cc: (forwardDen n j:ℝ)*(1/(2:ℝ)^n)<1:=by rw [←div_eq_mul_one_div];exact (div_lt_one pos).mpr dr
  have near_:=z.mpr ((mul_le_mul_of_nonneg_left s sp).trans_lt cc)
  apply (lt_div_iff₀ (by positivity)).mpr
  simpa only [normalizedStep,mul_comm] using near_
end MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Stern
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro f hf n i depth odd fit
  dsimp only
  intro small
  exact quadratic_gives_next hf depth odd fit small
