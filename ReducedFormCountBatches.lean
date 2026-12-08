import ReducedClassFormCounts
namespace PowerfulEuclid.ClassForms

def set0:List (ℕ×ℕ×ℕ):=[(241,12,20),(353,16,24),(401,20,12),(449,20,12)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set0_checked:set0.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set4:List (ℕ×ℕ×ℕ):=[(769,20,44),(977,20,28),(1009,20,28),(1201,16,40)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set4_checked:set4.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set8:List (ℕ×ℕ×ℕ):=[(1249,32,40),(1361,60,20),(1489,20,60),(1553,40,32)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set8_checked:set8.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set12:List (ℕ×ℕ×ℕ):=[(1601,56,24),(1697,28,52),(2017,12,68),(2081,60,20)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set12_checked:set12.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set16:List (ℕ×ℕ×ℕ):=[(2113,16,104),(2161,36,76),(2273,48,40),(2593,24,112)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set16_checked:set16.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set20:List (ℕ×ℕ×ℕ):=[(2609,84,28),(2689,24,64),(3041,84,44),(3089,40,32)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set20_checked:set20.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set24:List (ℕ×ℕ×ℕ):=[(3169,36,60),(3217,16,120),(3313,24,96),(3361,24,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set24_checked:set24.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set28:List (ℕ×ℕ×ℕ):=[(3617,60,68),(3761,80,24),(3793,36,140),(3889,36,52)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set28_checked:set28.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set32:List (ℕ×ℕ×ℕ):=[(4049,72,40),(4241,108,36),(4273,24,144),(4337,36,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set32_checked:set32.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set36:List (ℕ×ℕ×ℕ):=[(4513,24,160),(4657,24,112),(4673,52,60),(4801,56,88)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set36_checked:set36.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set40:List (ℕ×ℕ×ℕ):=[(5009,60,36),(5153,36,68),(5233,24,72),(5297,72,80)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set40_checked:set40.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set44:List (ℕ×ℕ×ℕ):=[(5393,72,96),(5441,68,36),(5521,60,100),(5569,32,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set44_checked:set44.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set48:List (ℕ×ℕ×ℕ):=[(5857,36,196)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set48_checked:set48.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set49:List (ℕ×ℕ×ℕ):=[(5953,44,132)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set49_checked:set49.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set50:List (ℕ×ℕ×ℕ):=[(6113,68,44)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set50_checked:set50.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set51:List (ℕ×ℕ×ℕ):=[(6257,76,84)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set51_checked:set51.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set52:List (ℕ×ℕ×ℕ):=[(6337,28,156)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set52_checked:set52.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set53:List (ℕ×ℕ×ℕ):=[(6529,80,96)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set53_checked:set53.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set54:List (ℕ×ℕ×ℕ):=[(6689,72,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set54_checked:set54.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set55:List (ℕ×ℕ×ℕ):=[(6737,76,68)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set55_checked:set55.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set56:List (ℕ×ℕ×ℕ):=[(6833,68,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set56_checked:set56.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set57:List (ℕ×ℕ×ℕ):=[(6961,52,156)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set57_checked:set57.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set58:List (ℕ×ℕ×ℕ):=[(6977,52,76)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set58_checked:set58.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set59:List (ℕ×ℕ×ℕ):=[(7121,104,40)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set59_checked:set59.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set60:List (ℕ×ℕ×ℕ):=[(7297,44,196)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set60_checked:set60.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set61:List (ℕ×ℕ×ℕ):=[(7393,32,136)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set61_checked:set61.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set62:List (ℕ×ℕ×ℕ):=[(7457,68,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set62_checked:set62.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set63:List (ℕ×ℕ×ℕ):=[(7649,116,76)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set63_checked:set63.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set64:List (ℕ×ℕ×ℕ):=[(7681,44,100)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set64_checked:set64.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set65:List (ℕ×ℕ×ℕ):=[(7793,48,88)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set65_checked:set65.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set66:List (ℕ×ℕ×ℕ):=[(7841,96,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set66_checked:set66.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set67:List (ℕ×ℕ×ℕ):=[(7873,44,212)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set67_checked:set67.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set68:List (ℕ×ℕ×ℕ):=[(7937,92,84)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set68_checked:set68.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set69:List (ℕ×ℕ×ℕ):=[(8161,88,112)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set69_checked:set69.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set70:List (ℕ×ℕ×ℕ):=[(8209,56,168)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set70_checked:set70.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set71:List (ℕ×ℕ×ℕ):=[(8273,64,104)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set71_checked:set71.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set72:List (ℕ×ℕ×ℕ):=[(8353,28,124)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set72_checked:set72.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set73:List (ℕ×ℕ×ℕ):=[(8369,96,48)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set73_checked:set73.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set74:List (ℕ×ℕ×ℕ):=[(8513,60,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set74_checked:set74.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set75:List (ℕ×ℕ×ℕ):=[(8609,160,48)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set75_checked:set75.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set76:List (ℕ×ℕ×ℕ):=[(8641,76,108)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set76_checked:set76.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set77:List (ℕ×ℕ×ℕ):=[(8689,44,100)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set77_checked:set77.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set78:List (ℕ×ℕ×ℕ):=[(8849,116,44)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set78_checked:set78.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set79:List (ℕ×ℕ×ℕ):=[(8929,60,100)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set79_checked:set79.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set80:List (ℕ×ℕ×ℕ):=[(9041,84,44)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set80_checked:set80.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set81:List (ℕ×ℕ×ℕ):=[(9137,56,88)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set81_checked:set81.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set82:List (ℕ×ℕ×ℕ):=[(9377,64,56)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set82_checked:set82.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set83:List (ℕ×ℕ×ℕ):=[(9473,80,80)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set83_checked:set83.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set84:List (ℕ×ℕ×ℕ):=[(9521,128,48)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set84_checked:set84.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set85:List (ℕ×ℕ×ℕ):=[(9601,48,144)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set85_checked:set85.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set86:List (ℕ×ℕ×ℕ):=[(9697,40,144)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set86_checked:set86.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

end PowerfulEuclid.ClassForms
