import CanonicalAreaLinear
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem locked_registers {s:Box} {a:ℕ} (lock:Locked s) (sm:s.m=2^(16+a)):registers a=encode s:=by
  obtain ⟨cell,unique⟩:=locked_depth lock sm
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  obtain ⟨i,sz,hit,live⟩:=fixed_live hf (seed 0 (hx 0)) fx (16+a)
  have id:i=(path a).j:=cell_ne _ _ _ (MinkowskiLocalSlopes.Mesh.Orbit.no_left_dyadic hf (unit (seed 0 (hx 0))) fx) hit (hx a)
  have idx:(path a).j=s.j:=id.symm.trans (unique i sz live)
  have form:path a=s:=((shape a).1.trans (by rw [idx,←cell]))
  rw [←encode_path,form]

private theorem linear_window {s:Box} {a U V T:ℕ} (lock:Locked s) (sm:s.m=2^(16+a))
    (past:areaThrough U) (anchor:16+a ≤ U) (steps:T+16+a ≤ U+1)
    (cap:6*(2:ℤ)^V < (s.b:ℤ)*s.d+(T:ℤ)*(min (s.b:ℤ) s.d)^2):areaThrough V:=by
  intro k hi
  by_cases early:16+k ≤ U
  · exact past k early
  have base:=denProduct_linear a (k-a)
  rw [show a+(k-a)=k by omega,locked_product lock sm,locked_registers lock sm] at base
  change (s.b:ℤ)*s.d+((k-a:ℕ):ℤ)*(min (s.b:ℤ) s.d)^2 ≤ _ at base
  have big:(T:ℤ) ≤ ((k-a:ℕ):ℤ):=by exact_mod_cast (by omega : T ≤ k-a)
  apply lt_of_lt_of_le _ base
  calc
    6*(2:ℤ)^(16+k) ≤ 6*2^V:=by gcongr <;> norm_num
    _ < _:=cap
    _ ≤ _:=add_le_add le_rfl (mul_le_mul_of_nonneg_right big (sq_nonneg _))

theorem area3429751 : areaThrough 3429751:=linear_window (a:=2999984) (T:=429735) locked3000000
  (by decide +kernel) area3429734 (by decide) (by decide) (by decide +kernel)

theorem five_of_later_area (later:∀ n:ℕ,3429751 < 16+n → 6*(2:ℤ)^(16+n) < denProduct n):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_of_canonical_area
  intro n _
  by_cases h:16+n ≤ 3429751
  · exact area3429751 n h
  · exact later n (by omega)
#print axioms area3429751
#print axioms five_of_later_area
end MinkowskiSeparation.Bisection

