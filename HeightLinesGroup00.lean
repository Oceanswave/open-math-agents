import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine41:clearLines 41 41=true:=by decide +kernel
theorem checkedLine73:clearLines 73 73=true:=by decide +kernel
theorem checkedLine89:clearLines 89 89=true:=by decide +kernel
theorem checkedLine137:clearLines 137 137=true:=by decide +kernel
theorem checkedLine233:clearLines 233 233=true:=by decide +kernel
theorem checkedLine241:clearLines 241 241=true:=by decide +kernel
theorem checkedLine281:clearLines 281 281=true:=by decide +kernel
theorem checkedLine313:clearLines 313 313=true:=by decide +kernel
theorem checkedLine353:clearLines 353 353=true:=by decide +kernel
theorem checkedLine401:clearLines 401 401=true:=by decide +kernel
theorem group00:∀bp∈([(41,41),(73,73),(89,89),(137,137),(233,233),(241,241),(281,281),(313,313),(353,353),(401,401)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine41
  · exact checkedLine73
  · exact checkedLine89
  · exact checkedLine137
  · exact checkedLine233
  · exact checkedLine241
  · exact checkedLine281
  · exact checkedLine313
  · exact checkedLine353
  · exact checkedLine401
end PowerfulEuclid.CongruentFilter
