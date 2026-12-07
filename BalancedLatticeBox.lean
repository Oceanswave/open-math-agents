import PrimitiveSquare
open private PowerfulEuclid.reduced_stop PowerfulEuclid.root_coprime PowerfulEuclid.span_mem PowerfulEuclid.ceil_le from SmallBox
namespace PowerfulEuclid
theorem balanced_coordinates {M H T t x y : ℕ} (tp : 0<T) (large : T<M) (low : 0<H)
    (small : t<M) (root : M∣t^4+1) (point : x ≡ t*y [MOD M])
    (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    let f:=stop T ⟨M,t,1,0,1⟩
    let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
    let R : ℤ := if f.s=1 then H else -1
    ∃ n∈denominators M H L R f.a f.u,
      ∃ m∈numerators H L R f.a f.b f.u f.v n,
        (x:ℤ)=m*f.a+n*f.b ∧ f.s*y=m*f.u-n*f.v := by
  let f:=stop T ⟨M,t,1,0,1⟩
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  have h : Valid T M t f ∧ f.a≤T := finite_basis large small
  have cop : f.a.Coprime f.b := PowerfulEuclid.reduced_stop _ _ (PowerfulEuclid.root_coprime root)
  have a0 : 0<f.a := by
    by_contra! z
    have eq : f.a=0 := by omega
    rw [eq,Nat.coprime_zero_left] at cop
    have := h.1.above
    omega
  obtain ⟨m,n,cx,cz⟩ := frame_for_point h.1 point
  have posM : (0:ℤ)<M := by exact_mod_cast (lt_trans tp large)
  have posA : (0:ℤ)<f.a := by exact_mod_cast a0
  have posU : (0:ℤ)<f.u := by exact_mod_cast h.1.positive
  have hx' : 1≤(x:ℤ) ∧ (x:ℤ)≤H := by omega
  have hz : L≤f.s*y ∧ f.s*y≤R := by
    rcases h.1.sign with s|s <;> simp [L,R,s] <;> omega
  obtain ⟨lb,ub,la,ua,lu,uu⟩ := PowerfulLattice.box_limits posM posA posU
    (by exact_mod_cast h.1.determinant) cx cz hx' hz
  refine ⟨n,PowerfulEuclid.span_mem.mpr ⟨(PowerfulEuclid.ceil_le posM).mpr lb,(Int.le_ediv_iff_mul_le posM).mpr ub⟩,m,
    PowerfulEuclid.span_mem.mpr ⟨max_le ((PowerfulEuclid.ceil_le posA).mpr la) ((PowerfulEuclid.ceil_le posU).mpr lu),
      le_min ((Int.le_ediv_iff_mul_le posA).mpr ua) ((Int.le_ediv_iff_mul_le posU).mpr uu)⟩,cx,cz⟩

end PowerfulEuclid
