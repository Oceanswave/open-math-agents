import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2
namespace MinkowskiSeparation.MixedGrowth.Chords

def block (s:ℕ→Bool) (m:ℕ):ℕ→ℕ
  | 0=>0
  | t+1=>2*block s m t+if s (m+t) then 1 else 0


theorem rec_block (s : ℕ → Bool) (a t : ℕ) :
    Nat.rec 0 (fun j v=>2*v+if s (a+j) then 1 else 0) t=block s a t := by
  induction t with
  | zero=>rfl
  | succ t ih=>simp [block,ih]
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def repeatWithin (s:ℕ → Bool) (C N:ℕ):Prop:=
  ∃ a b t:ℕ, a < b ∧ b+t ≤ N ∧ b+C ≤ t ∧ block s a t=block s b t

theorem hit_bounds {s:ℕ → Bool} {C q q' N:ℕ} (qp:0 < q) (room:4*q+3*C+2 ≤ N)
    (no:¬repeatWithin s C N) (hit:ℕ → Prop)
    (copy:∀ a L:ℕ, (∀ i:ℕ, a ≤ i → i ≤ a+L → ¬hit i) → block s a L=block s (a+q) L)
    (spaced:∀ i j:ℕ, i < j → hit i → hit j → i+q' ≤ j):
    ∃ t:ℕ, hit t ∧ t ≤ q+C ∧ q' ≤ t+q+C+2 := by
  classical
  have required (a:ℕ) (fits:2*(a+q)+C ≤ N):
      ∃ i:ℕ, a ≤ i ∧ i ≤ a+(a+q+C) ∧ hit i:=by
    by_contra! miss
    exact no ⟨a, a+q, a+q+C, by omega, by omega, le_rfl, copy _ _ miss⟩
  obtain ⟨t, _, upper, ht⟩:=required 0 (by omega)
  obtain ⟨v, after, cap, hv⟩:=required (t+1) (by omega)
  have d:=spaced t v (by omega) ht hv
  exact ⟨t, ht, by omega, by omega⟩

theorem schedule_repeat (s:ℕ → Bool) (q:ℕ → ℕ) (hit:ℕ → ℕ → Prop) (C:ℕ)
    (initial:q 0=1) (growth:∀ k:ℕ, q k < q (k+1))
    (law:∀ k:ℕ, q (k+2)=q (k+1)+q k ∨ 2*q (k+1)+q k ≤ q (k+2))
    (copy:∀ k a L:ℕ, (∀ i:ℕ, a ≤ i → i ≤ a+L → ¬hit k i) → 
      block s a L=block s (a+q k) L)
    (same:∀ k i j:ℕ, i < j → hit k i → hit k j → i+q (k+1) ≤ j)
    (adjacent:∀ k i j:ℕ, hit (k+1) i → hit (k+2) j → 
      i+q (k+1) ≤ j ∨ j+q (k+1) ≤ i):repeatWithin s C (400*(C+3)) := by
  classical
  by_contra no
  let e:=C+3
  have qpos (k:ℕ):0 < q k:=by
    induction k with
    | zero=>omega
    | succ k ih=>exact ih.trans (growth k)
  have window (k:ℕ) (small:q k ≤ 70*e):
      ∃ t:ℕ, hit k t ∧ t ≤ q k+e ∧ q (k+1) ≤ t+q k+e:=by
    obtain ⟨t, v, l, r⟩:=hit_bounds (qpos k) (by dsimp[e] at small;omega) no (hit k)
      (copy k) (same k)
    exact ⟨t, v, by dsimp[e];omega, by dsimp[e];omega⟩
  have cap (k:ℕ) (small:q k ≤ 70*e):q (k+1) ≤ 2*q k+2*e:=by
    obtain ⟨_, _, l, r⟩:=window k small
    omega
  have grows (k:ℕ):k < q k:=by
    induction k with
    | zero=>omega
    | succ k ih=>have h:=growth k;omega
  have ex:∃ k:ℕ, 2*e < q k:=⟨2*e, grows _⟩
  let k:=Nat.find ex
  have high:2*e < q k:=Nat.find_spec ex
  have kn:k≠0:=by intro v;rw [v, initial] at high;dsimp[e] at high;omega
  obtain ⟨p, pe⟩:=Nat.exists_eq_succ_of_ne_zero kn
  have prev:q p ≤ 2*e:=by
    have h:=Nat.find_min ex (m:=p) (by change p < k;omega)
    omega
  have Q:q k ≤ 6*e:=by have h:=cap p (by omega);rw [pe];exact h.trans (by omega)
  have Q1:q (k+1) ≤ 14*e:=by have h:=cap k (by omega);omega
  have Q2:q (k+2) ≤ 30*e:=by exact (cap (k+1) (by omega)).trans (by omega)
  have Q3:q (k+3) ≤ 62*e:=by exact (cap (k+2) (by omega)).trans (by omega)
  obtain ⟨i, vi, iu, il⟩:=window (k+1) (by omega)
  obtain ⟨j, vj, ju, jl⟩:=window (k+2) (by omega)
  obtain ⟨l, vl, lu, ll⟩:=window (k+3) (by omega)
  have h1:=growth k
  have h2:=growth (k+1)
  have L0:=law k
  have L1:=law (k+1)
  have L2:=law (k+2)
  have O1:=adjacent k i j vi vj
  have O2:=adjacent (k+1) j l vj vl
  have cap2:=cap (k+2) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at il jl ll h2 L1 L2 O2 cap2
  clear pe prev kn Q Q1 Q2 Q3
  omega

end MinkowskiSeparation.MixedGrowth.Chords.Rotation

namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def err (α : ℝ) (q : ℕ) (p : ℤ) : ℝ := q*α-p

structure Pair (α : ℝ) where
  q : ℕ
  r : ℕ
  p : ℤ
  b : ℤ
  positive : 0 < q
  ascending : q < r
  unit : (q:ℤ)*b-(r:ℤ)*p=1 ∨ (q:ℤ)*b-(r:ℤ)*p= -1
  opposite : err α q p * err α r b < 0
  shrinking : |err α r b| < |err α q p|
  small : |err α q p| < 1

namespace Pair
variable {α : ℝ}
noncomputable def coefficient (v : Pair α) : ℕ := ⌊|err α v.q v.p|/|err α v.r v.b|⌋₊

theorem right_ne (v : Pair α) : err α v.r v.b ≠ 0 := by
  intro eq
  have h:=v.opposite
  rw [eq,mul_zero] at h
  exact lt_irrefl _ h

theorem coeff_pos (v : Pair α) : 1 ≤ v.coefficient := by
  unfold coefficient
  have h: (1:ℝ) ≤ |err α v.q v.p|/|err α v.r v.b| := (one_le_div (abs_pos.mpr v.right_ne)).mpr v.shrinking.le
  exact (Nat.le_floor (by simpa using h))

theorem error_combination (v : Pair α) (a : ℕ) :
    err α (v.q+a*v.r) (v.p+(a:ℤ)*v.b)=err α v.q v.p+a*err α v.r v.b := by
  unfold err
  push_cast
  ring

theorem residual (v : Pair α) :
    let a:=v.coefficient
    let x:=err α v.q v.p
    let y:=err α v.r v.b
    (|x+a*y|=|x|-(a:ℝ)*|y|) ∧ |x+a*y| < |y| ∧ (x+a*y)*y ≤ 0 := by
  let a:=v.coefficient
  let x:=err α v.q v.p
  let y:=err α v.r v.b
  have yp:0 < |y|:=abs_pos.mpr v.right_ne
  have g:(a:ℝ) ≤ |x|/|y|:=Nat.floor_le (div_nonneg (abs_nonneg _) yp.le)
  have h:|x|/|y| < (a:ℝ)+1:=Nat.lt_floor_add_one _
  have lo:=(le_div_iff₀ yp).mp g
  have hi:=(div_lt_iff₀ yp).mp h
  change |x+a*y|=|x|-(a:ℝ)*|y| ∧ |x+a*y| < |y| ∧ (x+a*y)*y ≤ 0
  rcases mul_neg_iff.mp v.opposite with ⟨xp,yn⟩|⟨xn,yp_⟩
  · change 0 < x at xp;change y < 0 at yn
    rw [abs_of_pos xp,abs_of_neg yn] at lo hi ⊢
    have s:0 ≤ x+a*y:=by linarith only [lo]
    rw [abs_of_nonneg s]
    exact ⟨by ring,by linarith only [hi],mul_nonpos_of_nonneg_of_nonpos s yn.le⟩
  · change x < 0 at xn;change 0 < y at yp_
    rw [abs_of_neg xn,abs_of_pos yp_] at lo hi ⊢
    have s:x+a*y ≤ 0:=by linarith only [lo]
    rw [abs_of_nonpos s]
    exact ⟨by ring,by linarith only [hi],mul_nonpos_of_nonpos_of_nonneg s yp_.le⟩

theorem nonzero_error (irr : Irrational α) {q : ℕ} (qp : 0 < q) (p : ℤ) :
    err α q p ≠ 0 := by
  intro zero
  apply irr.ne_rational p q
  rw [Int.cast_natCast]
  apply (eq_div_iff (by exact_mod_cast qp.ne' : (q:ℝ) ≠ 0)).mpr
  unfold err at zero
  linarith only [zero]

noncomputable def next (irr : Irrational α) (v : Pair α) : Pair α := by
  let a:=v.coefficient
  have ap:1 ≤ a:=v.coeff_pos
  have mul:v.r ≤ a*v.r:=by simpa only [one_mul] using Nat.mul_le_mul_right v.r ap
  have big:v.r < v.q+a*v.r:=by have t:=v.positive;omega
  refine ⟨v.r,v.q+a*v.r,v.b,v.p+(a:ℤ)*v.b,v.positive.trans v.ascending,big,?_,?_,?_,v.shrinking.trans v.small⟩
  · push_cast
    rcases v.unit with h|h
    · right;linear_combination -h
    · left;linear_combination -h
  · rw [error_combination]
    have hp:=nonzero_error irr ((v.positive.trans v.ascending).trans big) (v.p+(a:ℤ)*v.b)
    rw [error_combination] at hp
    have le:=v.residual.2.2
    rw [mul_comm]
    exact lt_of_le_of_ne le (mul_ne_zero hp v.right_ne)
  · rw [error_combination]
    exact v.residual.2.1

noncomputable def start (lo : 1/6 < α) (hi : α < 1/5) : Pair α := by
  refine ⟨1,5,0,1,by decide,by decide,by decide,?_,?_,?_⟩
  all_goals norm_num [err]
  · exact mul_neg_of_pos_of_neg (by linarith only [lo]) (by linarith only [hi])
  · rw [abs_of_neg (by linarith only [hi]),abs_of_pos (by linarith only [lo])]
    linarith only [lo]
  · rw [abs_of_pos (by linarith only [lo])];linarith only [hi]

noncomputable def chain (irr : Irrational α) (lo : 1/6 < α) (hi : α < 1/5) : ℕ → Pair α
  | 0 => start lo hi
  | k+1 => (chain irr lo hi k).next irr

end Pair
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace Pair
variable {α : ℝ}

theorem coordinates (v : Pair α) (Q P : ℤ) :
    ∃ c d : ℤ, Q=c*v.q+d*v.r ∧ P=c*v.p+d*v.b := by
  let c:=Q*v.b-P*(v.r:ℤ)
  let d:=P*(v.q:ℤ)-Q*v.p
  rcases v.unit with h|h
  · refine ⟨c,d,?_,?_⟩ <;> dsimp [c,d]
    · linear_combination -Q*h
    · linear_combination -P*h
  · refine ⟨-c,-d,?_,?_⟩ <;> dsimp [c,d]
    · linear_combination Q*h
    · linear_combination P*h

theorem combination_signs {q r Q c d : ℤ} (qp : 0 < q) (rp : 0 < r)
    (lo : 0 < Q) (hi : Q < r) (eq : Q=c*q+d*r) :
    (1 ≤ c ∧ d ≤ 0) ∨ (c ≤ -1 ∧ 1 ≤ d) := by
  have not_large (h : 0 ≤ c) (k : 1 ≤ d) : False := by
    have a:=mul_nonneg h qp.le
    have b:=mul_le_mul_of_nonneg_right k rp.le
    linarith only [a,b,eq,hi]
  have not_small (h : c ≤ 0) (k : d ≤ 0) : False := by
    have a:=mul_nonpos_of_nonpos_of_nonneg h qp.le
    have b:=mul_nonpos_of_nonpos_of_nonneg k rp.le
    linarith only [a,b,eq,lo]
  by_cases h : 1 ≤ d
  · have neg : ¬0 ≤ c := fun hc=>not_large hc h
    exact Or.inr ⟨by omega,h⟩
  · have dn : d ≤ 0 := by omega
    have pos : ¬c ≤ 0 := fun hc=>not_small hc dn
    exact Or.inl ⟨by omega,dn⟩

theorem same_abs {v w : ℝ} (h : 0 ≤ v*w) : |v+w|=|v|+|w| := by
  rcases mul_nonneg_iff.mp h with ⟨vp,wp⟩|⟨vn,wn⟩
  · rw [abs_of_nonneg vp,abs_of_nonneg wp,abs_of_nonneg (add_nonneg vp wp)]
  · rw [abs_of_nonpos vn,abs_of_nonpos wn,abs_of_nonpos (add_nonpos vn wn)];ring

theorem best (v : Pair α) (Q P : ℤ) (lo : 0 < Q) (hi : Q < v.r) :
    |err α v.q v.p| ≤ |(Q:ℝ)*α-P| := by
  obtain ⟨c,d,hQ,hP⟩:=v.coordinates Q P
  obtain signs:=combination_signs (by exact_mod_cast v.positive) (by exact_mod_cast v.positive.trans v.ascending) lo hi hQ
  have cn : 1 ≤ |(c:ℝ)| := by
    rcases signs with ⟨h,_⟩|⟨h,_⟩
    · exact (by exact_mod_cast h : (1:ℝ) ≤ c).trans (le_abs_self _)
    · have g:(c:ℝ) ≤ -1:=by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [g])]
      linarith only [g]
  have cd : (c:ℝ)*d ≤ 0 := by
    rcases signs with ⟨h,k⟩|⟨h,k⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (by omega : 0 ≤ c)) (by exact_mod_cast k)
    · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : c ≤ 0)) (by exact_mod_cast (by omega : 0 ≤ d))
  have rep : (Q:ℝ)*α-P=(c:ℝ)*err α v.q v.p+(d:ℝ)*err α v.r v.b := by
    rw [hQ,hP];unfold err;push_cast;ring
  have aligned : 0 ≤ ((c:ℝ)*err α v.q v.p)*((d:ℝ)*err α v.r v.b) := by
    calc 0 ≤ ((c:ℝ)*d)*(err α v.q v.p*err α v.r v.b) := mul_nonneg_of_nonpos_of_nonpos cd v.opposite.le
         _ = _ := by ring
  rw [rep,same_abs aligned,abs_mul,abs_mul]
  have x:=mul_le_mul_of_nonneg_right cn (abs_nonneg (err α v.q v.p))
  have y:=mul_nonneg (abs_nonneg (d:ℝ)) (abs_nonneg (err α v.r v.b))
  linarith only [x,y]

theorem length_bound (v : Pair α) (irr : Irrational α) :
    |err α v.r v.b|+|err α (v.next irr).r (v.next irr).b| ≤ |err α v.q v.p| := by
  change |err α v.r v.b|+|err α (v.q+v.coefficient*v.r) (v.p+(v.coefficient:ℤ)*v.b)| ≤ _
  rw [error_combination,v.residual.1]
  have c:(1:ℝ) ≤ v.coefficient:=by exact_mod_cast v.coeff_pos
  have h:=mul_le_mul_of_nonneg_right c (abs_nonneg (err α v.r v.b))
  linarith only [h]

end Pair
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
noncomputable def orbit (α β : ℝ) (i : ℕ) : ℝ := β+i*α
noncomputable def digit (α β : ℝ) (i : ℕ) : Bool := decide (⌊orbit α β (i+1)⌋=⌊orbit α β i⌋)
def hit (α β : ℝ) (q : ℕ) (p : ℤ) (i : ℕ) : Prop :=
    ⌊orbit α β i+err α q p⌋≠⌊orbit α β i⌋

theorem floor_shift (α β : ℝ) (q : ℕ) (p : ℤ) (i : ℕ) :
    ⌊orbit α β (i+q)⌋=⌊orbit α β i+err α q p⌋+p := by
  have eq:orbit α β (i+q)=(orbit α β i+err α q p)+p:=by
    unfold orbit err;push_cast;ring
  rw [eq,Int.floor_add_intCast]

theorem copy_block (α β : ℝ) (q : ℕ) (p : ℤ) (a L : ℕ)
    (free : ∀ i : ℕ, a ≤ i → i ≤ a+L → ¬hit α β q p i) :
    block (digit α β) a L=block (digit α β) (a+q) L := by
  classical
  induction L with
  | zero=>rfl
  | succ L ih=>
    have prev:=ih (fun i lo hi=>free i lo (by omega))
    have same (i : ℕ) (lo : a ≤ i) (hi : i ≤ a+(L+1)) :
        ⌊orbit α β (i+q)⌋=⌊orbit α β i⌋+p := by
      have z:=free i lo hi
      unfold hit at z
      rw [floor_shift α β q p i,not_not.mp z]
    have l:=same (a+L) (by omega) (by omega)
    have r:=same (a+L+1) (by omega) (by omega)
    have bits:digit α β (a+q+L)=digit α β (a+L):=by
      unfold digit
      rw [show a+q+L+1=(a+L+1)+q by omega,show a+q+L=(a+L)+q by omega,r,l]
      simp
    rw [block.eq_2,block.eq_2,prev,bits]

theorem upper_strip {x e : ℝ} (ep : 0 < e) (hit_ : ⌊x+e⌋≠⌊x⌋) :
    ∃ m : ℤ, -e ≤ x-m ∧ x-m < 0 := by
  refine ⟨⌊x⌋+1,?_,?_⟩
  · push_cast
    by_contra! low
    apply hit_
    exact Int.floor_eq_iff.mpr ⟨by linarith only [Int.floor_le x,ep],by linarith only [low]⟩
  · push_cast;linarith only [Int.lt_floor_add_one x]

theorem lower_strip {x e : ℝ} (en : e < 0) (hit_ : ⌊x+e⌋≠⌊x⌋) :
    ∃ m : ℤ, 0 ≤ x-m ∧ x-m < -e := by
  refine ⟨⌊x⌋,sub_nonneg.mpr (Int.floor_le _),?_⟩
  by_contra! hi
  apply hit_
  exact Int.floor_eq_iff.mpr ⟨by linarith only [hi],by linarith only [Int.lt_floor_add_one x,en]⟩

theorem strip_difference {x y e : ℝ} (en : e≠0) (hx : ⌊x+e⌋≠⌊x⌋) (hy : ⌊y+e⌋≠⌊y⌋) :
    ∃ m n : ℤ, |(x-m)-(y-n)| < |e| := by
  rcases lt_or_gt_of_ne en with neg|pos
  · obtain ⟨m,l,r⟩:=lower_strip neg hx
    obtain ⟨n,a,b⟩:=lower_strip neg hy
    refine ⟨m,n,?_⟩
    rw [abs_of_neg neg,abs_lt]
    constructor <;> linarith only [l,r,a,b]
  · obtain ⟨m,l,r⟩:=upper_strip pos hx
    obtain ⟨n,a,b⟩:=upper_strip pos hy
    refine ⟨m,n,?_⟩
    rw [abs_of_pos pos,abs_lt]
    constructor <;> linarith only [l,r,a,b]

theorem opposite_difference {x y e d : ℝ} (op : e*d < 0)
    (hx : ⌊x+e⌋≠⌊x⌋) (hy : ⌊y+d⌋≠⌊y⌋) :
    ∃ m n : ℤ, (x-m)-(y-n)≠0 ∧ |(x-m)-(y-n)| < |e|+|d| := by
  rcases mul_neg_iff.mp op with ⟨ep,dn⟩|⟨en,dp⟩
  · obtain ⟨m,l,r⟩:=upper_strip ep hx
    obtain ⟨n,a,b⟩:=lower_strip dn hy
    have sign:(x-m)-(y-n) < 0:=by linarith only [r,a]
    refine ⟨m,n,sign.ne,?_⟩
    rw [abs_of_neg sign,abs_of_pos ep,abs_of_neg dn]
    linarith only [l,b]
  · obtain ⟨m,l,r⟩:=lower_strip en hx
    obtain ⟨n,a,b⟩:=upper_strip dp hy
    have sign:0 < (x-m)-(y-n):=by linarith only [l,b]
    refine ⟨m,n,sign.ne',?_⟩
    rw [abs_of_pos sign,abs_of_neg en,abs_of_pos dp]
    linarith only [r,a]

end MinkowskiSeparation.MixedGrowth.Chords.Rotation

namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

theorem apart {α β : ℝ} (v : Pair α) {i j : ℕ} {m n : ℤ} (ij : i < j)
    (close : |(orbit α β j-n)-(orbit α β i-m)| < |err α v.q v.p|) :
    i+v.r ≤ j := by
  by_contra! short
  have a:=v.best ((j:ℤ)-i) (n-m) (by omega) (by omega)
  have eq:(((j:ℤ)-i:ℤ):ℝ)*α-((n-m:ℤ):ℝ)=(orbit α β j-n)-(orbit α β i-m):=by
    unfold orbit;push_cast;ring
  rw [eq] at a
  exact not_lt_of_ge a close

theorem equal_time {x : ℝ} {m n : ℤ} (ne : (x-m)-(x-n)≠0)
    (short : |(x-m)-(x-n)| < 1) : False := by
  have eq:(x-m)-(x-n)=((n-m:ℤ):ℝ):=by push_cast;ring
  rw [eq] at short ne
  have z: n-m≠0:=by exact_mod_cast ne
  have a:=abs_lt.mp short
  have l:(-1:ℤ) < n-m:=by exact_mod_cast a.1
  have h:n-m < 1:=by exact_mod_cast a.2
  omega

theorem same_times {α β : ℝ} (v : Pair α) (i j : ℕ) (ij : i < j)
    (hi : hit α β v.q v.p i) (hj : hit α β v.q v.p j) : i+v.r ≤ j := by
  have nz:err α v.q v.p ≠ 0:=fun h=>by have g:=v.opposite;rw [h,zero_mul] at g;exact lt_irrefl _ g
  obtain ⟨n,m,close⟩:=strip_difference nz hj hi
  exact apart v ij close

theorem neighboring_times {α β : ℝ} (irr : Irrational α) (v : Pair α) (i j : ℕ)
    (hi : hit α β v.r v.b i) (hj : hit α β (v.next irr).r (v.next irr).b j) :
    i+v.r ≤ j ∨ j+v.r ≤ i := by
  obtain ⟨m,n,ne,small⟩:=opposite_difference (v.next irr).opposite hi hj
  have close:=small.trans_le (v.length_bound irr)
  rcases lt_trichotomy i j with lt|eq|gt
  · left;apply apart (m:=m) (n:=n) v lt
    rwa [abs_sub_comm]
  · subst j
    exact False.elim (equal_time ne (close.trans v.small))
  · exact Or.inr (apart v gt close)

theorem finite_sturmian_repeat {α : ℝ} (irr : Irrational α) (lo : 1/6 < α) (hi : α < 1/5)
    (β : ℝ) (C : ℕ) : repeatWithin (digit α β) C (400*(C+3)) := by
  let v:=Pair.chain irr lo hi
  refine schedule_repeat _ (fun k=>(v k).q) (fun k=>hit α β (v k).q (v k).p) C rfl
    (fun k=>(v k).ascending) ?_ (fun k=>copy_block α β (v k).q (v k).p)
    (fun k=>same_times (v k)) (fun k=>neighboring_times irr (v k))
  intro k
  let w:=v k
  change w.q+w.coefficient*w.r=w.r+w.q ∨ 2*w.r+w.q ≤ w.q+w.coefficient*w.r
  rcases (w.coeff_pos).eq_or_lt with eq|lt
  · left;rw [←eq,one_mul,Nat.add_comm]
  · right
    have h:=Nat.mul_le_mul_right w.r (show 2 ≤ w.coefficient by omega)
    omega

end MinkowskiSeparation.MixedGrowth.Chords.Rotation

namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace Pair
noncomputable def startSmall {α : ℝ} (irr : Irrational α) (pos : 0 < α) (half : α < 1/2) : Pair α := by
  let a:=⌊1/α⌋₊
  have lower:(a:ℝ)*α ≤ 1:=(le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have upper:1 < ((a:ℝ)+1)*α:=(div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have big:2 ≤ a:=Nat.le_floor ((le_div_iff₀ pos).mpr (by norm_num;linarith only [half]))
  have strict:(a:ℝ)*α < 1:=lower.lt_of_ne (fun eq=>
    nonzero_error irr (by omega : 0 < a) 1 (by unfold err;push_cast;linarith only [eq]))
  refine ⟨1,a,0,1,by decide,by omega,?_,?_,?_,?_⟩
  · left;simp
  all_goals simp only [err,Nat.cast_one,Int.cast_zero,Int.cast_one,one_mul,sub_zero]
  · exact mul_neg_of_pos_of_neg pos (by linarith only [strict])
  · rw [abs_of_pos pos,abs_of_neg (by linarith only [strict])]
    linarith only [upper]
  · rw [abs_of_pos pos];linarith only [half]

noncomputable def reflect {α : ℝ} (v : Pair α) : Pair (1-α) := by
  have mirror (q : ℕ) (p : ℤ) : err (1-α) q ((q:ℤ)-p)= -err α q p:=by
    unfold err;push_cast;ring
  refine ⟨v.q,v.r,(v.q:ℤ)-v.p,(v.r:ℤ)-v.b,v.positive,v.ascending,?_,?_,?_,?_⟩
  · rcases v.unit with h|h
    · right;linear_combination -h
    · left;linear_combination -h
  · simpa only [mirror,neg_mul_neg] using v.opposite
  · simpa only [mirror,abs_neg] using v.shrinking
  · simpa only [mirror,abs_neg] using v.small

theorem initial_pair {α : ℝ} (irr : Irrational α) (pos : 0 < α) (one : α < 1) :
    ∃ v : Pair α, v.q=1 := by
  rcases lt_trichotomy α (1/2) with small|equal|large
  · exact ⟨startSmall irr pos small,rfl⟩
  · exact False.elim (irr.ne_rational 1 2 (by norm_num;exact equal))
  · have other : Irrational (1-α):=by
      intro h
      obtain ⟨r,eq⟩:=h
      exact irr ⟨1-r,by push_cast;linarith only [eq]⟩
    let v:=startSmall other (sub_pos.mpr one) (by linarith only [large])
    have h:∃ w : Pair (1-(1-α)),w.q=1:=⟨reflect v,rfl⟩
    rwa [show 1-(1-α)=α by ring] at h

noncomputable def iterate {α : ℝ} (irr : Irrational α) (w : Pair α) : ℕ → Pair α
  | 0=>w
  | n+1=>(iterate irr w n).next irr
end Pair

/-- Every intercept and every irrational slope has a long repeated factor within the same finite horizon. -/
theorem all_slopes_repeat {α : ℝ} (irr : Irrational α) (lo : 0 < α) (hi : α < 1)
    (β : ℝ) (C : ℕ) : repeatWithin (digit α β) C (400*(C+3)) := by
  obtain ⟨base,unit⟩:=Pair.initial_pair irr lo hi
  let v:=Pair.iterate irr base
  refine schedule_repeat _ (fun k=>(v k).q) (fun k=>hit α β (v k).q (v k).p) C unit
    (fun k=>(v k).ascending) ?_ (fun k=>copy_block α β (v k).q (v k).p)
    (fun k=>same_times (v k)) (fun k=>neighboring_times irr (v k))
  intro k
  let w:=v k
  change w.q+w.coefficient*w.r=w.r+w.q ∨ 2*w.r+w.q ≤ w.q+w.coefficient*w.r
  rcases (w.coeff_pos).eq_or_lt with eq|lt
  · left;rw [←eq,one_mul,Nat.add_comm]
  · right
    have h:=Nat.mul_le_mul_right w.r (show 2 ≤ w.coefficient by omega)
    omega

end MinkowskiSeparation.MixedGrowth.Chords.Rotation

open MinkowskiSeparation.MixedGrowth.Chords.Rotation
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2.H2 := by
  intro α irr lo hi β C
  obtain ⟨a,b,t,l,r,d,eq⟩:=all_slopes_repeat irr lo hi β C
  refine ⟨a,b,t,l,r,d,?_⟩
  rw [←MinkowskiSeparation.MixedGrowth.Chords.rec_block (digit α β) a t,←MinkowskiSeparation.MixedGrowth.Chords.rec_block (digit α β) b t] at eq
  exact eq
