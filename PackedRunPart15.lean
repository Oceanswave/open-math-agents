import PackedRunData
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency.Packed
set_option maxRecDepth 24000
set_option maxHeartbeats 50000000
theorem batch15:(List.range 8).all (fun t=>squareOK (120+t))=true:=by decide +kernel
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency.Packed
