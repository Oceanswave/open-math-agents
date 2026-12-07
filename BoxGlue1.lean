import BoxCheck1
import BoxCheck18
import BoxCheck19
import BoxCheck20
import BoxCheck21
import BoxCheck22
import BoxCheck23
import BoxCheck24
import BoxCheck25
import BoxCheck26
import BoxCheck27
import BoxCheck28
import BoxCheck29
import BoxCheck30
import BoxCheck31
import BoxCheck32
import BoxCheck34
import BoxGlue0
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint64 : Cert ws 64 (⟨⟨-167772160,268435456,16777216,234881024⟩,⟨-159383552,268435456,33554432,243269632⟩⟩ : Region) (List.range 256) := divideCert .d joint61 joint63
theorem joint65 : Cert ws 64 (⟨⟨-159383552,268435456,16777216,234881024⟩,⟨-150994944,268435456,33554432,243269632⟩⟩ : Region) (List.range 256) := divideCert .d leaf75 leaf76
theorem joint66 : Cert ws 64 (⟨⟨-167772160,268435456,16777216,234881024⟩,⟨-150994944,268435456,33554432,243269632⟩⟩ : Region) (List.range 256) := divideCert .a joint64 joint65
theorem joint67 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-150994944,268435456,33554432,243269632⟩⟩ : Region) (List.range 256) := divideCert .c joint56 joint66
theorem joint68 : Cert ws 64 (⟨⟨-167772160,268435456,0,243269632⟩,⟨-150994944,268435456,16777216,251658240⟩⟩ : Region) (List.range 256) := divideCert .a leaf77 leaf78
theorem joint69 : Cert ws 64 (⟨⟨-167772160,268435456,0,243269632⟩,⟨-150994944,268435456,33554432,251658240⟩⟩ : Region) (List.range 256) := divideCert .c joint68 leaf79
theorem joint70 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-150994944,268435456,33554432,251658240⟩⟩ : Region) (List.range 256) := divideCert .d joint67 joint69
theorem joint71 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-134217728,268435456,33554432,251658240⟩⟩ : Region) (List.range 256) := divideCert .a joint70 leaf80
theorem joint72 : Cert ws 64 (⟨⟨-159383552,268435456,33554432,234881024⟩,⟨-155189248,268435456,41943040,239075328⟩⟩ : Region) (List.range 256) := divideCert .d leaf82 leaf83
theorem joint73 : Cert ws 64 (⟨⟨-159383552,268435456,33554432,234881024⟩,⟨-150994944,268435456,41943040,239075328⟩⟩ : Region) (List.range 256) := divideCert .a joint72 leaf84
theorem joint74 : Cert ws 64 (⟨⟨-159383552,268435456,41943040,234881024⟩,⟨-150994944,268435456,50331648,239075328⟩⟩ : Region) (List.range 256) := divideCert .a leaf85 leaf86
theorem joint75 : Cert ws 64 (⟨⟨-159383552,268435456,33554432,234881024⟩,⟨-150994944,268435456,50331648,239075328⟩⟩ : Region) (List.range 256) := divideCert .c joint73 joint74
theorem joint76 : Cert ws 64 (⟨⟨-159383552,268435456,33554432,234881024⟩,⟨-150994944,268435456,50331648,243269632⟩⟩ : Region) (List.range 256) := divideCert .d joint75 leaf87
theorem joint77 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,234881024⟩,⟨-150994944,268435456,50331648,243269632⟩⟩ : Region) (List.range 256) := divideCert .a leaf81 joint76
theorem joint78 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,234881024⟩,⟨-150994944,268435456,67108864,243269632⟩⟩ : Region) (List.range 256) := divideCert .c joint77 leaf88
theorem joint79 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,234881024⟩,⟨-150994944,268435456,67108864,251658240⟩⟩ : Region) (List.range 256) := divideCert .d joint78 leaf89
theorem joint80 : Cert ws 64 (⟨⟨-150994944,268435456,33554432,234881024⟩,⟨-142606336,268435456,50331648,243269632⟩⟩ : Region) (List.range 256) := divideCert .d leaf90 leaf91
theorem joint81 : Cert ws 64 (⟨⟨-150994944,268435456,33554432,234881024⟩,⟨-134217728,268435456,50331648,243269632⟩⟩ : Region) (List.range 256) := divideCert .a joint80 leaf92
theorem joint82 : Cert ws 64 (⟨⟨-150994944,268435456,50331648,234881024⟩,⟨-142606336,268435456,67108864,239075328⟩⟩ : Region) (List.range 256) := divideCert .c leaf93 leaf94
theorem joint83 : Cert ws 64 (⟨⟨-150994944,268435456,50331648,234881024⟩,⟨-142606336,268435456,67108864,243269632⟩⟩ : Region) (List.range 256) := divideCert .d joint82 leaf95
theorem joint84 : Cert ws 64 (⟨⟨-150994944,268435456,50331648,234881024⟩,⟨-134217728,268435456,67108864,243269632⟩⟩ : Region) (List.range 256) := divideCert .a joint83 leaf96
theorem joint85 : Cert ws 64 (⟨⟨-150994944,268435456,33554432,234881024⟩,⟨-134217728,268435456,67108864,243269632⟩⟩ : Region) (List.range 256) := divideCert .c joint81 joint84
theorem joint86 : Cert ws 64 (⟨⟨-150994944,268435456,33554432,234881024⟩,⟨-134217728,268435456,67108864,251658240⟩⟩ : Region) (List.range 256) := divideCert .d joint85 leaf97
theorem joint87 : Cert ws 64 (⟨⟨-167772160,268435456,33554432,234881024⟩,⟨-134217728,268435456,67108864,251658240⟩⟩ : Region) (List.range 256) := divideCert .a joint79 joint86
theorem joint88 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-134217728,268435456,67108864,251658240⟩⟩ : Region) (List.range 256) := divideCert .c joint71 joint87
theorem joint89 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-134217728,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint88 leaf98
theorem joint90 : Cert ws 64 (⟨⟨-201326592,268435456,0,234881024⟩,⟨-134217728,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint53 joint89
theorem joint91 : Cert ws 64 (⟨⟨-201326592,268435456,0,234881024⟩,⟨-134217728,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint90 leaf99
theorem joint92 : Cert ws 64 (⟨⟨-201326592,268435456,0,201326592⟩,⟨-134217728,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint41 joint91
theorem joint93 : Cert ws 64 (⟨⟨-201326592,268435456,0,201326592⟩,⟨-134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint92 leaf100
theorem joint94 : Cert ws 64 (⟨⟨-201326592,268435456,0,134217728⟩,⟨-134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1 joint93
theorem joint95 : Cert ws 64 (⟨⟨-268435456,268435456,0,134217728⟩,⟨-134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf5 joint94
theorem joint96 : Cert ws 64 (⟨⟨-268435456,268435456,0,0⟩,⟨-134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d leaf4 joint95
theorem joint97 : Cert ws 64 (⟨⟨-134217728,268435456,134217728,0⟩,⟨-67108864,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf102 leaf103
theorem joint98 : Cert ws 64 (⟨⟨-134217728,268435456,0,0⟩,⟨-67108864,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .c leaf101 joint97
theorem joint99 : Cert ws 64 (⟨⟨-58720256,268435456,234881024,100663296⟩,⟨-50331648,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .c leaf110 leaf111
theorem joint100 : Cert ws 64 (⟨⟨-67108864,268435456,234881024,100663296⟩,⟨-50331648,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a leaf109 joint99
theorem joint101 : Cert ws 64 (⟨⟨-67108864,268435456,234881024,67108864⟩,⟨-50331648,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf108 joint100
theorem joint102 : Cert ws 64 (⟨⟨-67108864,268435456,201326592,67108864⟩,⟨-50331648,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .c leaf107 joint101
theorem joint103 : Cert ws 64 (⟨⟨-50331648,268435456,251658240,100663296⟩,⟨-41943040,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf115 leaf116
theorem joint104 : Cert ws 64 (⟨⟨-50331648,268435456,234881024,100663296⟩,⟨-41943040,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .c leaf114 joint103
theorem joint105 : Cert ws 64 (⟨⟨-50331648,268435456,234881024,100663296⟩,⟨-33554432,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint104 leaf117
theorem joint106 : Cert ws 64 (⟨⟨-50331648,268435456,234881024,67108864⟩,⟨-33554432,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf113 joint105
theorem joint107 : Cert ws 64 (⟨⟨-50331648,268435456,201326592,67108864⟩,⟨-33554432,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .c leaf112 joint106
theorem joint108 : Cert ws 64 (⟨⟨-67108864,268435456,201326592,67108864⟩,⟨-33554432,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint102 joint107
theorem joint109 : Cert ws 64 (⟨⟨-67108864,268435456,201326592,0⟩,⟨-33554432,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf106 joint108
theorem joint110 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,0⟩,⟨-33554432,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .c leaf105 joint109
theorem joint111 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,0⟩,⟨0,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint110 leaf118
theorem joint112 : Cert ws 64 (⟨⟨-67108864,268435456,0,0⟩,⟨0,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .c leaf104 joint111
theorem joint113 : Cert ws 64 (⟨⟨-134217728,268435456,0,0⟩,⟨0,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint98 joint112
theorem joint114 : Cert ws 64 (⟨⟨-134217728,268435456,134217728,184549376⟩,⟨-100663296,268435456,201326592,201326592⟩⟩ : Region) (List.range 256) := divideCert .c leaf122 leaf123
theorem joint115 : Cert ws 64 (⟨⟨-134217728,268435456,134217728,167772160⟩,⟨-100663296,268435456,201326592,201326592⟩⟩ : Region) (List.range 256) := divideCert .d leaf121 joint114
theorem joint116 : Cert ws 64 (⟨⟨-134217728,268435456,134217728,167772160⟩,⟨-100663296,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .c joint115 leaf124
theorem joint117 : Cert ws 64 (⟨⟨-134217728,268435456,134217728,134217728⟩,⟨-100663296,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .d leaf120 joint116
theorem joint118 : Cert ws 64 (⟨⟨-100663296,268435456,201326592,167772160⟩,⟨-83886080,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .d leaf127 leaf128
theorem joint119 : Cert ws 64 (⟨⟨-83886080,268435456,201326592,184549376⟩,⟨-67108864,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .c leaf130 leaf131
theorem joint120 : Cert ws 64 (⟨⟨-83886080,268435456,201326592,167772160⟩,⟨-67108864,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .d leaf129 joint119
theorem joint121 : Cert ws 64 (⟨⟨-100663296,268435456,201326592,167772160⟩,⟨-67108864,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .a joint118 joint120
theorem joint122 : Cert ws 64 (⟨⟨-100663296,268435456,134217728,167772160⟩,⟨-67108864,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .c leaf126 joint121
theorem joint123 : Cert ws 64 (⟨⟨-100663296,268435456,134217728,134217728⟩,⟨-67108864,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .d leaf125 joint122
theorem joint124 : Cert ws 64 (⟨⟨-134217728,268435456,134217728,134217728⟩,⟨-67108864,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .a joint117 joint123
theorem joint125 : Cert ws 64 (⟨⟨-134217728,268435456,0,134217728⟩,⟨-67108864,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .c leaf119 joint124
theorem joint126 : Cert ws 64 (⟨⟨-134217728,268435456,92274688,226492416⟩,⟨-125829120,268435456,100663296,230686720⟩⟩ : Region) (List.range 256) := divideCert .a leaf137 leaf138
theorem joint127 : Cert ws 64 (⟨⟨-134217728,268435456,83886080,226492416⟩,⟨-125829120,268435456,100663296,230686720⟩⟩ : Region) (List.range 256) := divideCert .c leaf136 joint126
end MinkowskiProjective.Bounds.Eight
