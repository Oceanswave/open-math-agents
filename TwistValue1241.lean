import TwistValueBlocks
namespace PowerfulEuclid.TwistSymbols.TwistValue1241
set_option maxRecDepth 60000
set_option maxHeartbeats 120000000
private theorem block0:segment 1241 0 128=34:=by decide +kernel
private theorem block128:segment 1241 128 128=64:=by decide +kernel
private theorem block256:segment 1241 256 128=-14:=by decide +kernel
private theorem block384:segment 1241 384 128=4:=by decide +kernel
private theorem block512:segment 1241 512 128=-52:=by decide +kernel
private theorem block640:segment 1241 640 128=-8:=by decide +kernel
private theorem block768:segment 1241 768 128=38:=by decide +kernel
private theorem block896:segment 1241 896 128=-4:=by decide +kernel
private theorem block1024:segment 1241 1024 128=64:=by decide +kernel
private theorem block1152:segment 1241 1152 89=2:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
theorem value:twist 1241=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (block1152))))))))))
#print axioms value
end PowerfulEuclid.TwistSymbols.TwistValue1241
