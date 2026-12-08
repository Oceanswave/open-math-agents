import CommonPrefixSwapRays
namespace MinkowskiSeparation.Swaps.Distortion

def traceTest (area tr L:ℕ) (up:Bool):Bool:=
  let a:=area^4
  let b:=(area+1)^4
  let N:=if up then 2^L*b else 2^L*a
  let D:=if up then a else b
  decide (D ≤ N ∧ if up then (N+D)^2<N*D*tr^2 else N*D*tr^2<(N+D)^2)

theorem rational_trace_test {N D tr:ℕ} {lam:ℝ} (dp:0<D) (fit:D≤N)
    (lp:1<lam) (eig:lam^2+1=(tr:ℝ)*lam):
    ((N+D)^2 < N*D*tr^2 ↔ (N:ℝ)/D < lam^2) ∧
    (N*D*tr^2 < (N+D)^2 ↔ lam^2 < (N:ℝ)/D):=by
  have dp':0<(D:ℝ):=by exact_mod_cast dp
  have one:1 ≤ (N:ℝ)/D:=(one_le_div dp').mpr (by exact_mod_cast fit)
  obtain ⟨low,high⟩:=trace_margin eig lp one
  constructor
  · rw [←high]
    have bridge:(((N:ℝ)/D+1)^2 < ((N:ℝ)/D)*(tr:ℝ)^2) ↔
        ((N:ℝ)+D)^2 < N*D*(tr:ℝ)^2:=by
      rw [show (N:ℝ)/D+1=((N:ℝ)+D)/D by field_simp,div_pow,div_mul_eq_mul_div]
      rw [div_lt_div_iff₀ (sq_pos_of_pos dp') dp']
      calc ((N:ℝ)+D)^2*D < N*(tr:ℝ)^2*(D:ℝ)^2 ↔
           ((N:ℝ)+D)^2*D < (N*D*(tr:ℝ)^2)*D:=by ring_nf
           _ ↔ _:=mul_lt_mul_iff_left₀ dp'
    rw [bridge];norm_cast
  · rw [←low]
    have bridge:(((N:ℝ)/D)*(tr:ℝ)^2 < ((N:ℝ)/D+1)^2) ↔
        N*D*(tr:ℝ)^2 < ((N:ℝ)+D)^2:=by
      rw [show (N:ℝ)/D+1=((N:ℝ)+D)/D by field_simp,div_pow,div_mul_eq_mul_div]
      rw [div_lt_div_iff₀ dp' (sq_pos_of_pos dp')]
      calc N*(tr:ℝ)^2*(D:ℝ)^2 < ((N:ℝ)+D)^2*D ↔
           (N*D*(tr:ℝ)^2)*D < ((N:ℝ)+D)^2*D:=by ring_nf
           _ ↔ _:=mul_lt_mul_iff_left₀ dp'
    rw [bridge];norm_cast

theorem traceTest_sound {area tr L:ℕ} (ap:0<area) {lam:ℝ} (lp:1<lam) (eig:lam^2+1=(tr:ℝ)*lam) (up:Bool)
    (hit:traceTest area tr L up=true):
    let q:ℝ:=(1+1/(area:ℝ))^4
    if up then q*2^L < lam^2 else q*lam^2 < 2^L:=by
  have pos:0<(area:ℝ):=by exact_mod_cast ap
  have add:0<(area:ℝ)+1:=by positivity
  have q:(1+1/(area:ℝ))^4=((area:ℝ)+1)^4/(area:ℝ)^4:=by rw [←div_pow];congr 1;field_simp
  cases up
  · simp only [traceTest,Bool.false_eq_true,if_false,decide_eq_true_eq] at hit
    have e:=(rational_trace_test (by positivity) hit.1 lp eig).2.mp hit.2
    simp only [Bool.false_eq_true,if_false,q]
    push_cast at e
    have h:=(lt_div_iff₀ (pow_pos add 4)).mp e
    rw [div_mul_eq_mul_div,div_lt_iff₀ (pow_pos pos 4)]
    linarith only [h]
  · simp only [traceTest,if_true,decide_eq_true_eq] at hit
    have e:=(rational_trace_test (by positivity) hit.1 lp eig).1.mp hit.2
    simp only [if_true,q]
    push_cast at e
    convert e using 1 <;> ring

#print axioms rational_trace_test
#print axioms traceTest_sound
end MinkowskiSeparation.Swaps.Distortion

