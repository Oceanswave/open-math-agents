import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution:OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1.H3:=by
  intro n i cases_
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cases_
  rcases cases_ with A|A|A|A|A
  all_goals obtain ⟨rfl,rfl⟩:=A
  · exact ⟨10,by decide,by decide +kernel⟩
  · exact ⟨11,by decide,by decide +kernel⟩
  · exact ⟨12,by decide,by decide +kernel⟩
  · exact ⟨16,by decide,by decide +kernel⟩
  · exact ⟨18,by decide,by decide +kernel⟩
