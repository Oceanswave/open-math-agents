-- Credit: @Oceanswave
import OMAStatements.S_mo_237035
import Mathlib

namespace OMA.P_mo_237035

private lemma end_apply_eq_mul {a : AddSubgroup ℚ} {x₀ : ℚ} (hx₀ : x₀ ∈ a) (hx₀_ne : x₀ ≠ 0)
    (φ : AddMonoid.End a) (x : a) :
    (φ x : ℚ) = ((φ ⟨x₀, hx₀⟩ : ℚ) / x₀) * (x : ℚ) := by
  let r : ℚ := (x : ℚ) / x₀
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hr : (r.den : ℚ) * (x : ℚ) = (r.num : ℚ) * x₀ := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (x : ℚ) / x₀ := r.num_div_den
    have h2 : (r.num : ℚ) * x₀ = (x : ℚ) * (r.den : ℚ) :=
      (div_eq_div_iff hden hx₀_ne).mp h1
    rw [mul_comm, ← h2]
  have hsub : r.den • x = r.num • (⟨x₀, hx₀⟩ : a) := by
    apply Subtype.ext
    change a.subtype (r.den • x) = a.subtype (r.num • (⟨x₀, hx₀⟩ : a))
    rw [map_nsmul, map_zsmul, AddSubgroup.subtype_apply, AddSubgroup.subtype_apply,
      nsmul_eq_mul, zsmul_eq_mul]
    exact hr
  have hφ : r.den • φ x = r.num • φ ⟨x₀, hx₀⟩ := by
    have := congrArg φ hsub
    rwa [map_nsmul, map_zsmul] at this
  have hφq : (r.den : ℚ) * (φ x : ℚ) = (r.num : ℚ) * (φ ⟨x₀, hx₀⟩ : ℚ) := by
    have := congrArg a.subtype hφ
    simpa only [map_nsmul, map_zsmul, AddSubgroup.subtype_apply,
      nsmul_eq_mul, zsmul_eq_mul] using this
  have hmul : (r.den : ℚ) * x₀ * (φ x : ℚ) =
      (r.den : ℚ) * x₀ * (((φ ⟨x₀, hx₀⟩ : ℚ) / x₀) * (x : ℚ)) := by
    calc (r.den : ℚ) * x₀ * (φ x : ℚ)
        = x₀ * ((r.den : ℚ) * (φ x : ℚ)) := by ring
      _ = x₀ * ((r.num : ℚ) * (φ ⟨x₀, hx₀⟩ : ℚ)) := by rw [hφq]
      _ = ((r.num : ℚ) * x₀) * (φ ⟨x₀, hx₀⟩ : ℚ) := by ring
      _ = ((r.den : ℚ) * (x : ℚ)) * (φ ⟨x₀, hx₀⟩ : ℚ) := by rw [← hr]
      _ = (r.den : ℚ) * (x₀ * ((φ ⟨x₀, hx₀⟩ : ℚ) / x₀)) * (x : ℚ) := by
          rw [mul_div_cancel₀ _ hx₀_ne]; ring
      _ = (r.den : ℚ) * x₀ * (((φ ⟨x₀, hx₀⟩ : ℚ) / x₀) * (x : ℚ)) := by ring
  exact mul_left_cancel₀ (mul_ne_zero hden hx₀_ne) hmul

private lemma isDomain_and_isPID_of_injective_rat {R : Type*} [CommRing R]
    (f : R →+* ℚ) (hf : Function.Injective f) :
    IsDomain R ∧ IsPrincipalIdealRing R := by
  refine ⟨Function.Injective.isDomain f hf, ⟨fun I => ?_⟩⟩
  by_cases hI : I = ⊥
  · rw [hI]
    exact bot_isPrincipal
  · have hex : ∃ y ∈ I, y ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (le_antisymm (fun y hy => (Submodule.mem_bot R).mpr (h y hy)) bot_le)
    obtain ⟨y₀, hy₀I, hy₀_ne⟩ := hex
    have hnum_mem : ∀ y ∈ I, ((f y).num.natAbs : R) ∈ I := fun y hy => by
      let qy := f y
      have hden : (qy.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr qy.den_ne_zero
      have hq : f ((qy.den : R) * y) = f (qy.num : R) := by
        rw [map_mul, map_natCast, map_intCast]
        calc (qy.den : ℚ) * qy
            = (qy.den : ℚ) * ((qy.num : ℚ) / (qy.den : ℚ)) :=
                congrArg ((qy.den : ℚ) * ·) qy.num_div_den.symm
          _ = (qy.num : ℚ) := mul_div_cancel₀ _ hden
      have hnumI : (qy.num : R) ∈ I := by
        rw [← hf hq]
        exact I.mul_mem_left (qy.den : R) hy
      rcases Int.natAbs_eq qy.num with hpos | hneg
      · have hcast : (qy.num.natAbs : R) = (qy.num : R) := by
          conv_rhs => rw [hpos]
          rw [Int.cast_natCast]
        rwa [hcast]
      · have hcast : (qy.num.natAbs : R) = -(qy.num : R) := by
          conv_rhs => rw [hneg]
          rw [Int.cast_neg, Int.cast_natCast, neg_neg]
        rw [hcast]
        exact I.neg_mem hnumI
    have hS : ∃ n : ℕ, 0 < n ∧ (n : R) ∈ I := by
      refine ⟨(f y₀).num.natAbs, ?_, hnum_mem y₀ hy₀I⟩
      have hf0 : f y₀ ≠ 0 := fun h => hy₀_ne (hf (h.trans (map_zero f).symm))
      exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hf0)
    classical
    let d := Nat.find hS
    have hd_pos : 0 < d := (Nat.find_spec hS).1
    have hd_mem : (d : R) ∈ I := (Nat.find_spec hS).2
    refine ⟨⟨(d : R), le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hd_mem)⟩⟩
    intro x hx
    rw [Ideal.mem_span_singleton]
    let q := f x
    have hx_natAbs : (q.num.natAbs : R) ∈ I := hnum_mem x hx
    have hrem_mem : ((q.num.natAbs % d : ℕ) : R) ∈ I := by
      have hdiv := Nat.div_add_mod q.num.natAbs d
      have hcast : ((q.num.natAbs % d : ℕ) : R) =
          (q.num.natAbs : R) - (d : R) * ((q.num.natAbs / d : ℕ) : R) := by
        have h1 : ((d * (q.num.natAbs / d) + q.num.natAbs % d : ℕ) : R) = (q.num.natAbs : R) :=
          congrArg (Nat.cast (R := R)) hdiv
        rw [Nat.cast_add, Nat.cast_mul] at h1
        exact eq_sub_of_add_eq' h1
      rw [hcast]
      exact I.sub_mem hx_natAbs (I.mul_mem_right _ hd_mem)
    have hrem_zero : q.num.natAbs % d = 0 := by
      by_contra hne
      exact Nat.find_min hS (Nat.mod_lt _ hd_pos) ⟨Nat.pos_of_ne_zero hne, hrem_mem⟩
    obtain ⟨m, hm⟩ : d ∣ q.num.natAbs := Nat.dvd_of_mod_eq_zero hrem_zero
    have hk : ∃ k : ℤ, q.num = (d : ℤ) * k := by
      rcases Int.natAbs_eq q.num with hpos | hneg
      · refine ⟨(m : ℤ), ?_⟩
        rw [hpos, hm, Nat.cast_mul]
      · refine ⟨-(m : ℤ), ?_⟩
        rw [hneg, hm, Nat.cast_mul, mul_neg]
    obtain ⟨k, hk⟩ := hk
    let u : ℤ := Int.gcdA q.num (q.den : ℤ)
    let v : ℤ := Int.gcdB q.num (q.den : ℤ)
    have hbezout : (1 : ℤ) = q.num * u + (q.den : ℤ) * v := by
      have hgcd : Int.gcd q.num (q.den : ℤ) = 1 := q.reduced
      have h := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
      rw [hgcd, Nat.cast_one] at h
      exact h
    let inv_den : R := (u : R) * x + (v : R)
    have hinv : f inv_den = (q.den : ℚ)⁻¹ := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have hbezq : (1 : ℚ) = (q.num : ℚ) * (u : ℚ) + (q.den : ℚ) * (v : ℚ) := by
        exact_mod_cast hbezout
      have hmul_q : (q.den : ℚ) * q = (q.num : ℚ) := by
        calc (q.den : ℚ) * q
            = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
                congrArg ((q.den : ℚ) * ·) q.num_div_den.symm
          _ = (q.num : ℚ) := mul_div_cancel₀ _ hden
      simp only [inv_den, map_add, map_mul, map_intCast]
      have hmul : (q.den : ℚ) * ((u : ℚ) * q + (v : ℚ)) = (q.den : ℚ) * (q.den : ℚ)⁻¹ := by
        rw [mul_inv_cancel₀ hden, mul_add]
        calc (q.den : ℚ) * ((u : ℚ) * q) + (q.den : ℚ) * (v : ℚ)
            = (u : ℚ) * ((q.den : ℚ) * q) + (q.den : ℚ) * (v : ℚ) := by ring
          _ = (u : ℚ) * (q.num : ℚ) + (q.den : ℚ) * (v : ℚ) := by rw [hmul_q]
          _ = (q.num : ℚ) * (u : ℚ) + (q.den : ℚ) * (v : ℚ) := by ring
          _ = 1 := hbezq.symm
      exact mul_left_cancel₀ hden hmul
    refine ⟨(k : R) * inv_den, hf ?_⟩
    change q = f ((d : R) * ((k : R) * inv_den))
    symm
    rw [map_mul, map_mul, map_natCast, map_intCast, hinv, ← mul_assoc,
      ← Int.cast_natCast d, ← Int.cast_mul (d : ℤ) k, ← hk, ← div_eq_mul_inv, q.num_div_den]

end OMA.P_mo_237035

theorem OMA.solution : type_of% @OMA.S_mo_237035.main := by
  intro a ha
  have hex : ∃ x₀ : ℚ, x₀ ∈ a ∧ x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr (h x hx)) bot_le)
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex
  let eval : AddMonoid.End a →+* ℚ :=
    { toFun := fun φ => (φ ⟨x₀, hx₀⟩ : ℚ) / x₀
      map_one' := div_self hx₀_ne
      map_mul' := fun φ ψ => by
        change (φ (ψ ⟨x₀, hx₀⟩) : ℚ) / x₀ =
          ((φ ⟨x₀, hx₀⟩ : ℚ) / x₀) * ((ψ ⟨x₀, hx₀⟩ : ℚ) / x₀)
        rw [OMA.P_mo_237035.end_apply_eq_mul hx₀ hx₀_ne φ (ψ ⟨x₀, hx₀⟩), mul_div_assoc]
      map_zero' := zero_div x₀
      map_add' := fun φ ψ => add_div _ _ _ }
  have heval_inj : Function.Injective eval := by
    intro φ ψ h
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    have h1 := OMA.P_mo_237035.end_apply_eq_mul hx₀ hx₀_ne φ x
    have h2 := OMA.P_mo_237035.end_apply_eq_mul hx₀ hx₀_ne ψ x
    exact h1.trans ((congrArg (· * (x : ℚ)) h).trans h2.symm)
  let center := Subring.center (AddMonoid.End a)
  exact OMA.P_mo_237035.isDomain_and_isPID_of_injective_rat
    (eval.comp center.subtype) (heval_inj.comp Subtype.val_injective)
