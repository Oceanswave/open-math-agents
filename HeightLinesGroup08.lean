import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine3089:clearLines 3089 3089=true:=by decide +kernel
theorem checkedLine3169:clearLines 3169 3169=true:=by decide +kernel
theorem checkedLine3209:clearLines 3209 3209=true:=by decide +kernel
theorem checkedLine3217:clearLines 3217 3217=true:=by decide +kernel
theorem checkedLine3257:clearLines 3257 3257=true:=by decide +kernel
theorem checkedLine3281:clearLines 3281 193=true:=by decide +kernel
theorem checkedLine3313:clearLines 3313 3313=true:=by decide +kernel
theorem checkedLine3361:clearLines 3361 3361=true:=by decide +kernel
theorem checkedLine3433:clearLines 3433 3433=true:=by decide +kernel
theorem checkedLine3449:clearLines 3449 3449=true:=by decide +kernel
theorem group08:∀bp∈([(3089,3089),(3169,3169),(3209,3209),(3217,3217),(3257,3257),(3281,193),(3313,3313),(3361,3361),(3433,3433),(3449,3449)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine3089
  · exact checkedLine3169
  · exact checkedLine3209
  · exact checkedLine3217
  · exact checkedLine3257
  · exact checkedLine3281
  · exact checkedLine3313
  · exact checkedLine3361
  · exact checkedLine3433
  · exact checkedLine3449
end PowerfulEuclid.CongruentFilter
