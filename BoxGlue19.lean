import BoxCheck156
import BoxCheck157
import BoxCheck306
import BoxCheck307
import BoxCheck308
import BoxCheck309
import BoxCheck310
import BoxCheck311
import BoxCheck312
import BoxCheck313
import BoxCheck314
import BoxCheck315
import BoxCheck316
import BoxCheck317
import BoxCheck318
import BoxCheck319
import BoxCheck320
import BoxCheck321
import BoxCheck322
import BoxGlue10
import BoxGlue14
import BoxGlue18
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint1216 : Cert ws 64 (⟨⟨-25165824,251658240,268435456,201326592⟩,⟨-16777216,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .b leaf1231 leaf1232
theorem joint1217 : Cert ws 64 (⟨⟨-33554432,251658240,268435456,201326592⟩,⟨-16777216,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .a joint1215 joint1216
theorem joint1218 : Cert ws 64 (⟨⟨-33554432,251658240,268435456,201326592⟩,⟨-16777216,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .d joint1217 leaf1233
theorem joint1219 : Cert ws 64 (⟨⟨-33554432,234881024,268435456,201326592⟩,⟨-16777216,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .b leaf1227 joint1218
theorem joint1220 : Cert ws 64 (⟨⟨-16777216,251658240,268435456,201326592⟩,⟨0,260046848,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .a leaf1235 leaf1236
theorem joint1221 : Cert ws 64 (⟨⟨-16777216,260046848,268435456,201326592⟩,⟨0,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .a leaf1237 leaf1238
theorem joint1222 : Cert ws 64 (⟨⟨-16777216,251658240,268435456,201326592⟩,⟨0,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .b joint1220 joint1221
theorem joint1223 : Cert ws 64 (⟨⟨-16777216,251658240,268435456,201326592⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .d joint1222 leaf1239
theorem joint1224 : Cert ws 64 (⟨⟨-16777216,234881024,268435456,201326592⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .b leaf1234 joint1223
theorem joint1225 : Cert ws 64 (⟨⟨-33554432,234881024,268435456,201326592⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .a joint1219 joint1224
theorem joint1226 : Cert ws 64 (⟨⟨-33554432,234881024,268435456,201326592⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1225 leaf1240
theorem joint1227 : Cert ws 64 (⟨⟨-33554432,201326592,268435456,201326592⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1226 joint1226
theorem joint1228 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,201326592⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1213 joint1227
theorem joint1229 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,134217728⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1193 joint1228
theorem joint1230 : Cert ws 64 (⟨⟨-67108864,134217728,268435456,134217728⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint945 joint1229
theorem joint1231 : Cert ws 64 (⟨⟨-134217728,134217728,268435456,134217728⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint937 joint1230
theorem joint1232 : Cert ws 64 (⟨⟨-134217728,134217728,268435456,0⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint931 joint1231
theorem joint1233 : Cert ws 64 (⟨⟨-134217728,0,268435456,0⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint640 joint1232
theorem joint1234 : Cert ws 64 (⟨⟨-268435456,0,268435456,0⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf628 joint1233
theorem joint1235 : Cert ws 64 (⟨⟨-268435456,-268435456,268435456,0⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf627 joint1234
theorem joint1236 : Cert ws 64 (⟨⟨16777216,96468992,268435456,0⟩,⟨25165824,100663296,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .a leaf1247 leaf1248
theorem joint1237 : Cert ws 64 (⟨⟨16777216,92274688,268435456,0⟩,⟨25165824,100663296,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .b leaf1246 joint1236
theorem joint1238 : Cert ws 64 (⟨⟨16777216,92274688,268435456,0⟩,⟨25165824,100663296,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d joint1237 leaf1249
theorem joint1239 : Cert ws 64 (⟨⟨16777216,83886080,268435456,0⟩,⟨25165824,100663296,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b leaf1245 joint1238
theorem joint1240 : Cert ws 64 (⟨⟨25165824,92274688,268435456,0⟩,⟨33554432,100663296,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .a leaf1251 leaf1252
theorem joint1241 : Cert ws 64 (⟨⟨25165824,92274688,268435456,0⟩,⟨33554432,100663296,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d joint1240 leaf1253
theorem joint1242 : Cert ws 64 (⟨⟨25165824,83886080,268435456,0⟩,⟨33554432,100663296,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b leaf1250 joint1241
theorem joint1243 : Cert ws 64 (⟨⟨16777216,83886080,268435456,0⟩,⟨33554432,100663296,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a joint1239 joint1242
theorem joint1244 : Cert ws 64 (⟨⟨16777216,83886080,268435456,0⟩,⟨33554432,100663296,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint1243 leaf1254
theorem joint1245 : Cert ws 64 (⟨⟨16777216,67108864,268435456,0⟩,⟨33554432,100663296,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf1244 joint1244
theorem joint1246 : Cert ws 64 (⟨⟨0,67108864,268435456,0⟩,⟨33554432,100663296,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf1243 joint1245
theorem joint1247 : Cert ws 64 (⟨⟨0,67108864,268435456,0⟩,⟨33554432,100663296,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint1246 leaf1255
theorem joint1248 : Cert ws 64 (⟨⟨0,109051904,268435456,0⟩,⟨8388608,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf1257 leaf1258
theorem joint1249 : Cert ws 64 (⟨⟨0,100663296,268435456,0⟩,⟨8388608,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b leaf1256 joint1248
theorem joint1250 : Cert ws 64 (⟨⟨12582912,100663296,268435456,0⟩,⟨16777216,104857600,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .d leaf1260 leaf1261
theorem joint1251 : Cert ws 64 (⟨⟨8388608,100663296,268435456,0⟩,⟨16777216,104857600,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .a leaf1259 joint1250
theorem joint1252 : Cert ws 64 (⟨⟨12582912,104857600,268435456,4194304⟩,⟨16777216,109051904,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .b leaf1264 leaf1265
theorem joint1253 : Cert ws 64 (⟨⟨12582912,104857600,268435456,0⟩,⟨16777216,109051904,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .d leaf1263 joint1252
theorem joint1254 : Cert ws 64 (⟨⟨8388608,104857600,268435456,0⟩,⟨16777216,109051904,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .a leaf1262 joint1253
theorem joint1255 : Cert ws 64 (⟨⟨8388608,100663296,268435456,0⟩,⟨16777216,109051904,268435456,8388608⟩⟩ : Region) (List.range 256) := divideCert .b joint1251 joint1254
theorem joint1256 : Cert ws 64 (⟨⟨12582912,104857600,268435456,8388608⟩,⟨16777216,109051904,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf1268 leaf1269
theorem joint1257 : Cert ws 64 (⟨⟨12582912,100663296,268435456,8388608⟩,⟨16777216,109051904,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b leaf1267 joint1256
theorem joint1258 : Cert ws 64 (⟨⟨8388608,100663296,268435456,8388608⟩,⟨16777216,109051904,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a leaf1266 joint1257
theorem joint1259 : Cert ws 64 (⟨⟨8388608,100663296,268435456,0⟩,⟨16777216,109051904,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d joint1255 joint1258
theorem joint1260 : Cert ws 64 (⟨⟨8388608,109051904,268435456,8388608⟩,⟨12582912,113246208,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf1271 leaf1272
theorem joint1261 : Cert ws 64 (⟨⟨12582912,109051904,268435456,12582912⟩,⟨16777216,113246208,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b leaf1274 leaf1275
theorem joint1262 : Cert ws 64 (⟨⟨12582912,109051904,268435456,8388608⟩,⟨16777216,113246208,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf1273 joint1261
theorem joint1263 : Cert ws 64 (⟨⟨8388608,109051904,268435456,8388608⟩,⟨16777216,113246208,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a joint1260 joint1262
theorem joint1264 : Cert ws 64 (⟨⟨8388608,113246208,268435456,8388608⟩,⟨12582912,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf1276 leaf1277
theorem joint1265 : Cert ws 64 (⟨⟨8388608,113246208,268435456,8388608⟩,⟨16777216,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a joint1264 leaf1278
theorem joint1266 : Cert ws 64 (⟨⟨8388608,109051904,268435456,8388608⟩,⟨16777216,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b joint1263 joint1265
theorem joint1267 : Cert ws 64 (⟨⟨8388608,109051904,268435456,0⟩,⟨16777216,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf1270 joint1266
theorem joint1268 : Cert ws 64 (⟨⟨8388608,100663296,268435456,0⟩,⟨16777216,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b joint1259 joint1267
theorem joint1269 : Cert ws 64 (⟨⟨0,100663296,268435456,0⟩,⟨16777216,117440512,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a joint1249 joint1268
theorem joint1270 : Cert ws 64 (⟨⟨8388608,113246208,268435456,16777216⟩,⟨16777216,117440512,268435456,25165824⟩⟩ : Region) (List.range 256) := divideCert .a leaf1282 leaf1283
theorem joint1271 : Cert ws 64 (⟨⟨8388608,109051904,268435456,16777216⟩,⟨16777216,117440512,268435456,25165824⟩⟩ : Region) (List.range 256) := divideCert .b leaf1281 joint1270
theorem joint1272 : Cert ws 64 (⟨⟨8388608,109051904,268435456,16777216⟩,⟨16777216,117440512,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint1271 leaf1284
theorem joint1273 : Cert ws 64 (⟨⟨8388608,100663296,268435456,16777216⟩,⟨16777216,117440512,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf1280 joint1272
theorem joint1274 : Cert ws 64 (⟨⟨0,100663296,268435456,16777216⟩,⟨16777216,117440512,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf1279 joint1273
theorem joint1275 : Cert ws 64 (⟨⟨0,100663296,268435456,0⟩,⟨16777216,117440512,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint1269 joint1274
theorem joint1276 : Cert ws 64 (⟨⟨4194304,117440512,268435456,16777216⟩,⟨8388608,121634816,268435456,25165824⟩⟩ : Region) (List.range 256) := divideCert .d leaf1287 leaf1288
theorem joint1277 : Cert ws 64 (⟨⟨4194304,117440512,268435456,16777216⟩,⟨8388608,125829120,268435456,25165824⟩⟩ : Region) (List.range 256) := divideCert .b joint1276 leaf1289
theorem joint1278 : Cert ws 64 (⟨⟨0,117440512,268435456,16777216⟩,⟨8388608,125829120,268435456,25165824⟩⟩ : Region) (List.range 256) := divideCert .a leaf1286 joint1277
theorem joint1279 : Cert ws 64 (⟨⟨0,117440512,268435456,16777216⟩,⟨8388608,125829120,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint1278 leaf1290
end MinkowskiProjective.Bounds.Eight
