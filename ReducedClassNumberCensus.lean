import ReducedFormCountBatches
namespace PowerfulEuclid.ClassForms
private theorem glue {a b:List (ℕ×ℕ×ℕ)} {p:(ℕ×ℕ×ℕ)→Bool} (ha:a.all p=true) (hb:b.all p=true):(a++b).all p=true:=by rw [List.all_append,ha,hb];rfl
def classPairs:List (ℕ×ℕ×ℕ):=set0 ++ set4 ++ set8 ++ set12 ++ set16 ++ set20 ++ set24 ++ set28 ++ set32 ++ set36 ++ set40 ++ set44 ++ set48 ++ set49 ++ set50 ++ set51 ++ set52 ++ set53 ++ set54 ++ set55 ++ set56 ++ set57 ++ set58 ++ set59 ++ set60 ++ set61 ++ set62 ++ set63 ++ set64 ++ set65 ++ set66 ++ set67 ++ set68 ++ set69 ++ set70 ++ set71 ++ set72 ++ set73 ++ set74 ++ set75 ++ set76 ++ set77 ++ set78 ++ set79 ++ set80 ++ set81 ++ set82 ++ set83 ++ set84 ++ set85 ++ set86
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem counts_checked:classPairs.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=
  (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue set0_checked set4_checked) set8_checked) set12_checked) set16_checked) set20_checked) set24_checked) set28_checked) set32_checked) set36_checked) set40_checked) set44_checked) set48_checked) set49_checked) set50_checked) set51_checked) set52_checked) set53_checked) set54_checked) set55_checked) set56_checked) set57_checked) set58_checked) set59_checked) set60_checked) set61_checked) set62_checked) set63_checked) set64_checked) set65_checked) set66_checked) set67_checked) set68_checked) set69_checked) set70_checked) set71_checked) set72_checked) set73_checked) set74_checked) set75_checked) set76_checked) set77_checked) set78_checked) set79_checked) set80_checked) set81_checked) set82_checked) set83_checked) set84_checked) set85_checked) set86_checked)
theorem pair_counts (v:ℕ×ℕ×ℕ) (h:v∈classPairs):count v.1=v.2.1 ∧ count (2*v.1)=v.2.2:=of_decide_eq_true (List.all_eq_true.mp counts_checked v h)
#print axioms pair_counts
end PowerfulEuclid.ClassForms
