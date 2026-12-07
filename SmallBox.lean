import Reconstruct

namespace PowerfulEuclid
open Finset

private theorem root_coprime {M t : ℕ} (root : M∣t^4+1) : t.Coprime M := by
  apply Nat.coprime_of_dvd
  intro p prime pt pm
  have first : p∣t^4 := dvd_pow pt (by decide)
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right first).mpr (pm.trans root))

private theorem reduced_stop (H : ℕ) (f : Frame) (orig : f.a.Coprime f.b) :
    (stop H f).a.Coprime (stop H f).b := by
  rw [stop]
  split
  next again =>
    apply reduced_stop
    change (f.b%f.a).gcd f.a=1
    rw [←Nat.gcd_rec]
    exact orig
  next done => exact orig
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

def ceil (x d : ℤ) : ℤ := -((-x)/d)

private theorem ceil_le {a d x : ℤ} (pos : 0<d) : ceil a d≤x ↔ a≤x*d := by
  unfold ceil
  have h : -((-a)/d)≤x ↔ -x≤(-a)/d := by omega
  rw [h,Int.le_ediv_iff_mul_le pos,neg_mul,neg_le_neg_iff]

def span (l r : ℤ) : List ℤ :=
  (List.range (r-l+1).toNat).map fun (i : ℕ) => l+(i:ℤ)

private theorem span_mem {l r x : ℤ} : x∈span l r ↔ l≤x ∧ x≤r := by
  simp only [span,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,e⟩
    have hn : 0≤(i:ℤ) := Int.natCast_nonneg _
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨(x-l).toNat,by omega,by omega⟩

def denominators (M H L R a u : ℤ) : List ℤ := span (ceil (u-a*R) M) ((u*H-a*L)/M)

def numerators (H L R a b u v n : ℤ) : List ℤ :=
  span (max (ceil (1-b*n) a) (ceil (L+v*n) u)) (min ((H-b*n)/a) ((R+v*n)/u))

theorem small_coordinates {M H t x y : ℕ} (large : H<M) (low : 0<H)
    (small : t<M) (root : M∣t^4+1) (point : x ≡ t*y [MOD M])
    (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    let f:=stop H ⟨M,t,1,0,1⟩
    let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
    let R : ℤ := if f.s=1 then H else -1
    ∃ n∈denominators M H L R f.a f.u,
      ∃ m∈numerators H L R f.a f.b f.u f.v n,
        (x:ℤ)=m*f.a+n*f.b ∧ f.s*y=m*f.u-n*f.v := by
  let f:=stop H ⟨M,t,1,0,1⟩
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  have h : Valid H M t f ∧ f.a≤H := finite_basis large small
  have cop : f.a.Coprime f.b := reduced_stop _ _ (root_coprime root)
  have a0 : 0<f.a := by
    by_contra! z
    have eq : f.a=0 := by omega
    rw [eq,Nat.coprime_zero_left] at cop
    have := h.1.above
    omega
  obtain ⟨m,n,cx,cz⟩ := frame_for_point h.1 point
  have posM : (0:ℤ)<M := by exact_mod_cast (lt_trans low large)
  have posA : (0:ℤ)<f.a := by exact_mod_cast a0
  have posU : (0:ℤ)<f.u := by exact_mod_cast h.1.positive
  have hx' : 1≤(x:ℤ) ∧ (x:ℤ)≤H := by omega
  have hz : L≤f.s*y ∧ f.s*y≤R := by
    rcases h.1.sign with s|s <;> simp [L,R,s] <;> omega
  obtain ⟨lb,ub,la,ua,lu,uu⟩ := PowerfulLattice.box_limits posM posA posU
    (by exact_mod_cast h.1.determinant) cx cz hx' hz
  refine ⟨n,span_mem.mpr ⟨(ceil_le posM).mpr lb,(Int.le_ediv_iff_mul_le posM).mpr ub⟩,m,
    span_mem.mpr ⟨max_le ((ceil_le posA).mpr la) ((ceil_le posU).mpr lu),
      le_min ((Int.le_ediv_iff_mul_le posA).mpr ua) ((Int.le_ediv_iff_mul_le posU).mpr uu)⟩,cx,cz⟩

end PowerfulEuclid
