import OMAReductions.R_oeis_a048820_R1_H3_R17_H2_R1_H1_R1
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H2_R1_H1_R1.H3 := by
  rintro x ⟨c,cp,bound⟩ approx
  obtain ⟨B,large⟩:=exists_nat_gt (1/c^200)
  obtain ⟨p,q,big,small⟩:=approx B
  have qp:0<q:=by omega
  have le:=pow_le_pow_left₀ cp.le (bound p q qp) 200
  have qr:(B:ℝ)<q:=by exact_mod_cast big
  have gap:1<(q:ℝ)*c^200:=(div_lt_iff₀ (pow_pos cp 200)).mp (large.trans qr)
  exact (not_lt_of_ge (gap.le.trans (mul_le_mul_of_nonneg_left le (by positivity)))) small
