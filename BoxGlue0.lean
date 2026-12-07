import BoxCheck0
import BoxCheck1
import BoxCheck10
import BoxCheck11
import BoxCheck12
import BoxCheck13
import BoxCheck14
import BoxCheck15
import BoxCheck16
import BoxCheck17
import BoxCheck18
import BoxCheck2
import BoxCheck3
import BoxCheck4
import BoxCheck5
import BoxCheck6
import BoxCheck7
import BoxCheck8
import BoxCheck9
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint0 : Cert ws 64 (⟨⟨268435456,-268435456,0,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1 leaf2
theorem joint1 : Cert ws 64 (⟨⟨-201326592,268435456,0,134217728⟩,⟨-134217728,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .c leaf6 leaf7
theorem joint2 : Cert ws 64 (⟨⟨-184549376,268435456,0,226492416⟩,⟨-167772160,268435456,33554432,234881024⟩⟩ : Region) (List.range 256) := divideCert .c leaf11 leaf12
theorem joint3 : Cert ws 64 (⟨⟨-184549376,268435456,0,218103808⟩,⟨-167772160,268435456,33554432,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf10 joint2
theorem joint4 : Cert ws 64 (⟨⟨-201326592,268435456,0,218103808⟩,⟨-167772160,268435456,33554432,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf9 joint3
theorem joint5 : Cert ws 64 (⟨⟨-201326592,268435456,0,218103808⟩,⟨-167772160,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .c joint4 leaf13
theorem joint6 : Cert ws 64 (⟨⟨-201326592,268435456,0,201326592⟩,⟨-167772160,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf8 joint5
theorem joint7 : Cert ws 64 (⟨⟨-159383552,268435456,41943040,230686720⟩,⟨-150994944,268435456,50331648,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf20 leaf21
theorem joint8 : Cert ws 64 (⟨⟨-159383552,268435456,33554432,230686720⟩,⟨-150994944,268435456,50331648,234881024⟩⟩ : Region) (List.range 256) := divideCert .c leaf19 joint7
theorem joint9 : Cert ws 64 (⟨⟨-159383552,268435456,33554432,226492416⟩,⟨-150994944,268435456,50331648,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf18 joint8
theorem joint10 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,226492416⟩,⟨-150994944,268435456,50331648,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf17 joint9
theorem joint11 : Cert ws 64 (⟨⟨-159383552,268435456,50331648,226492416⟩,⟨-150994944,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf23 leaf24
theorem joint12 : Cert ws 64 (⟨⟨-167772160,268435456,50331648,226492416⟩,⟨-150994944,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf22 joint11
theorem joint13 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,226492416⟩,⟨-150994944,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .c joint10 joint12
theorem joint14 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,218103808⟩,⟨-150994944,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf16 joint13
theorem joint15 : Cert ws 64 (⟨⟨-150994944,268435456,58720256,230686720⟩,⟨-142606336,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf29 leaf30
theorem joint16 : Cert ws 64 (⟨⟨-150994944,268435456,50331648,230686720⟩,⟨-142606336,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .c leaf28 joint15
theorem joint17 : Cert ws 64 (⟨⟨-150994944,268435456,50331648,226492416⟩,⟨-142606336,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf27 joint16
theorem joint18 : Cert ws 64 (⟨⟨-150994944,268435456,50331648,226492416⟩,⟨-134217728,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .a joint17 leaf31
theorem joint19 : Cert ws 64 (⟨⟨-150994944,268435456,33554432,226492416⟩,⟨-134217728,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .c leaf26 joint18
theorem joint20 : Cert ws 64 (⟨⟨-150994944,268435456,33554432,218103808⟩,⟨-134217728,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf25 joint19
theorem joint21 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,218103808⟩,⟨-134217728,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .a joint14 joint20
theorem joint22 : Cert ws 64 (⟨⟨-167772160,268435456,0,218103808⟩,⟨-134217728,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .c leaf15 joint21
theorem joint23 : Cert ws 64 (⟨⟨-167772160,268435456,0,201326592⟩,⟨-134217728,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf14 joint22
theorem joint24 : Cert ws 64 (⟨⟨-201326592,268435456,0,201326592⟩,⟨-134217728,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := divideCert .a joint6 joint23
theorem joint25 : Cert ws 64 (⟨⟨-167772160,268435456,67108864,201326592⟩,⟨-134217728,268435456,134217728,218103808⟩⟩ : Region) (List.range 256) := divideCert .c leaf33 leaf34
theorem joint26 : Cert ws 64 (⟨⟨-150994944,268435456,67108864,218103808⟩,⟨-134217728,268435456,100663296,226492416⟩⟩ : Region) (List.range 256) := divideCert .c leaf36 leaf37
theorem joint27 : Cert ws 64 (⟨⟨-150994944,268435456,67108864,226492416⟩,⟨-142606336,268435456,83886080,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf38 leaf39
theorem joint28 : Cert ws 64 (⟨⟨-142606336,268435456,67108864,226492416⟩,⟨-134217728,268435456,83886080,230686720⟩⟩ : Region) (List.range 256) := divideCert .c leaf40 leaf41
theorem joint29 : Cert ws 64 (⟨⟨-142606336,268435456,67108864,230686720⟩,⟨-134217728,268435456,75497472,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf42 leaf43
theorem joint30 : Cert ws 64 (⟨⟨-142606336,268435456,67108864,230686720⟩,⟨-134217728,268435456,83886080,234881024⟩⟩ : Region) (List.range 256) := divideCert .c joint29 leaf44
theorem joint31 : Cert ws 64 (⟨⟨-142606336,268435456,67108864,226492416⟩,⟨-134217728,268435456,83886080,234881024⟩⟩ : Region) (List.range 256) := divideCert .d joint28 joint30
theorem joint32 : Cert ws 64 (⟨⟨-150994944,268435456,67108864,226492416⟩,⟨-134217728,268435456,83886080,234881024⟩⟩ : Region) (List.range 256) := divideCert .a joint27 joint31
theorem joint33 : Cert ws 64 (⟨⟨-142606336,268435456,83886080,226492416⟩,⟨-134217728,268435456,100663296,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf46 leaf47
theorem joint34 : Cert ws 64 (⟨⟨-150994944,268435456,83886080,226492416⟩,⟨-134217728,268435456,100663296,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf45 joint33
theorem joint35 : Cert ws 64 (⟨⟨-150994944,268435456,67108864,226492416⟩,⟨-134217728,268435456,100663296,234881024⟩⟩ : Region) (List.range 256) := divideCert .c joint32 joint34
theorem joint36 : Cert ws 64 (⟨⟨-150994944,268435456,67108864,218103808⟩,⟨-134217728,268435456,100663296,234881024⟩⟩ : Region) (List.range 256) := divideCert .d joint26 joint35
theorem joint37 : Cert ws 64 (⟨⟨-167772160,268435456,67108864,218103808⟩,⟨-134217728,268435456,100663296,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf35 joint36
theorem joint38 : Cert ws 64 (⟨⟨-167772160,268435456,67108864,218103808⟩,⟨-134217728,268435456,134217728,234881024⟩⟩ : Region) (List.range 256) := divideCert .c joint37 leaf48
theorem joint39 : Cert ws 64 (⟨⟨-167772160,268435456,67108864,201326592⟩,⟨-134217728,268435456,134217728,234881024⟩⟩ : Region) (List.range 256) := divideCert .d joint25 joint38
theorem joint40 : Cert ws 64 (⟨⟨-201326592,268435456,67108864,201326592⟩,⟨-134217728,268435456,134217728,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf32 joint39
theorem joint41 : Cert ws 64 (⟨⟨-201326592,268435456,0,201326592⟩,⟨-134217728,268435456,134217728,234881024⟩⟩ : Region) (List.range 256) := divideCert .c joint24 joint40
theorem joint42 : Cert ws 64 (⟨⟨-176160768,268435456,8388608,234881024⟩,⟨-167772160,268435456,16777216,239075328⟩⟩ : Region) (List.range 256) := divideCert .a leaf52 leaf53
theorem joint43 : Cert ws 64 (⟨⟨-176160768,268435456,0,234881024⟩,⟨-167772160,268435456,16777216,239075328⟩⟩ : Region) (List.range 256) := divideCert .c leaf51 joint42
theorem joint44 : Cert ws 64 (⟨⟨-176160768,268435456,0,239075328⟩,⟨-171966464,268435456,8388608,243269632⟩⟩ : Region) (List.range 256) := divideCert .d leaf54 leaf55
theorem joint45 : Cert ws 64 (⟨⟨-176160768,268435456,0,239075328⟩,⟨-167772160,268435456,8388608,243269632⟩⟩ : Region) (List.range 256) := divideCert .a joint44 leaf56
theorem joint46 : Cert ws 64 (⟨⟨-176160768,268435456,0,239075328⟩,⟨-167772160,268435456,16777216,243269632⟩⟩ : Region) (List.range 256) := divideCert .c joint45 leaf57
theorem joint47 : Cert ws 64 (⟨⟨-176160768,268435456,0,234881024⟩,⟨-167772160,268435456,16777216,243269632⟩⟩ : Region) (List.range 256) := divideCert .d joint43 joint46
theorem joint48 : Cert ws 64 (⟨⟨-184549376,268435456,0,234881024⟩,⟨-167772160,268435456,16777216,243269632⟩⟩ : Region) (List.range 256) := divideCert .a leaf50 joint47
theorem joint49 : Cert ws 64 (⟨⟨-184549376,268435456,0,234881024⟩,⟨-167772160,268435456,33554432,243269632⟩⟩ : Region) (List.range 256) := divideCert .c joint48 leaf58
theorem joint50 : Cert ws 64 (⟨⟨-184549376,268435456,0,234881024⟩,⟨-167772160,268435456,33554432,251658240⟩⟩ : Region) (List.range 256) := divideCert .d joint49 leaf59
theorem joint51 : Cert ws 64 (⟨⟨-201326592,268435456,0,234881024⟩,⟨-167772160,268435456,33554432,251658240⟩⟩ : Region) (List.range 256) := divideCert .a leaf49 joint50
theorem joint52 : Cert ws 64 (⟨⟨-201326592,268435456,0,234881024⟩,⟨-167772160,268435456,67108864,251658240⟩⟩ : Region) (List.range 256) := divideCert .c joint51 leaf60
theorem joint53 : Cert ws 64 (⟨⟨-201326592,268435456,0,234881024⟩,⟨-167772160,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint52 leaf61
theorem joint54 : Cert ws 64 (⟨⟨-167772160,268435456,0,239075328⟩,⟨-159383552,268435456,16777216,243269632⟩⟩ : Region) (List.range 256) := divideCert .c leaf63 leaf64
theorem joint55 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-159383552,268435456,16777216,243269632⟩⟩ : Region) (List.range 256) := divideCert .d leaf62 joint54
theorem joint56 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-150994944,268435456,16777216,243269632⟩⟩ : Region) (List.range 256) := divideCert .a joint55 leaf65
theorem joint57 : Cert ws 64 (⟨⟨-167772160,268435456,16777216,234881024⟩,⟨-163577856,268435456,25165824,239075328⟩⟩ : Region) (List.range 256) := divideCert .d leaf66 leaf67
theorem joint58 : Cert ws 64 (⟨⟨-167772160,268435456,16777216,234881024⟩,⟨-159383552,268435456,25165824,239075328⟩⟩ : Region) (List.range 256) := divideCert .a joint57 leaf68
theorem joint59 : Cert ws 64 (⟨⟨-163577856,268435456,25165824,234881024⟩,⟨-159383552,268435456,33554432,239075328⟩⟩ : Region) (List.range 256) := divideCert .d leaf70 leaf71
theorem joint60 : Cert ws 64 (⟨⟨-167772160,268435456,25165824,234881024⟩,⟨-159383552,268435456,33554432,239075328⟩⟩ : Region) (List.range 256) := divideCert .a leaf69 joint59
theorem joint61 : Cert ws 64 (⟨⟨-167772160,268435456,16777216,234881024⟩,⟨-159383552,268435456,33554432,239075328⟩⟩ : Region) (List.range 256) := divideCert .c joint58 joint60
theorem joint62 : Cert ws 64 (⟨⟨-167772160,268435456,16777216,239075328⟩,⟨-159383552,268435456,25165824,243269632⟩⟩ : Region) (List.range 256) := divideCert .a leaf72 leaf73
theorem joint63 : Cert ws 64 (⟨⟨-167772160,268435456,16777216,239075328⟩,⟨-159383552,268435456,33554432,243269632⟩⟩ : Region) (List.range 256) := divideCert .c joint62 leaf74
end MinkowskiProjective.Bounds.Eight
