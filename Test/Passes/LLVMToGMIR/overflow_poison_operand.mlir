// RUN: veir-opt %s --print-op-generic -p=canonicalize,llvm-to-gmir > %t
// RUN: filecheck %s --input-file=%t --check-prefix=GMIR
// RUN: not grep -E 'with\.overflow|llvm\.extractvalue|llvm\.mlir\.poison|llvm\.struct' %t
// RUN: veir-interpret %t | filecheck %s
// RUN: %if ctree %{ veir-interpret --ctree %t | filecheck %s %}

// `canonicalize` does not fold an overflow intrinsic with a poison operand, so `llvm-to-gmir`
// lowers it and the `llvm.extractvalue`s of its struct to the generic opcode with two results,
// and both results are poison. The last intrinsic has no poison operand. No LLVM struct, poison,
// intrinsic or `llvm.extractvalue` is left.

// GMIR:     %[[C:[0-9]+]] = "gmir.g_constant"() <{"value" = 100 : i8}> : () -> i8
// GMIR:     %[[D:[0-9]+]] = "gmir.g_constant"() <{"value" = 27 : i8}> : () -> i8
// GMIR:     %[[P:[0-9]+]] = "gmir.g_poison"() : () -> i8
// GMIR:     "gmir.g_saddo"(%[[C]], %[[P]]) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_uaddo"(%[[P]], %[[C]]) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_ssubo"(%[[C]], %[[P]]) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_usubo"(%[[P]], %[[C]]) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_smulo"(%[[C]], %[[P]]) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_umulo"(%[[P]], %[[C]]) : (i8, i8) -> (i8, i1)
// GMIR:     "gmir.g_saddo"(%[[C]], %[[D]]) : (i8, i8) -> (i8, i1)

"builtin.module"() ({
  "func.func"() <{sym_name = "main",
      function_type = () -> (i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1)}> ({
    %c = "llvm.mlir.constant"() <{value = 100 : i8}> : () -> i8
    %d = "llvm.mlir.constant"() <{value = 27 : i8}> : () -> i8
    %poison = "llvm.mlir.poison"() : () -> i8
    %p0 = "llvm.intr.sadd.with.overflow"(%c, %poison) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v0 = "llvm.extractvalue"(%p0) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o0 = "llvm.extractvalue"(%p0) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p1 = "llvm.intr.uadd.with.overflow"(%poison, %c) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v1 = "llvm.extractvalue"(%p1) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o1 = "llvm.extractvalue"(%p1) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p2 = "llvm.intr.ssub.with.overflow"(%c, %poison) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v2 = "llvm.extractvalue"(%p2) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o2 = "llvm.extractvalue"(%p2) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p3 = "llvm.intr.usub.with.overflow"(%poison, %c) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v3 = "llvm.extractvalue"(%p3) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o3 = "llvm.extractvalue"(%p3) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p4 = "llvm.intr.smul.with.overflow"(%c, %poison) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v4 = "llvm.extractvalue"(%p4) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o4 = "llvm.extractvalue"(%p4) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p5 = "llvm.intr.umul.with.overflow"(%poison, %c) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v5 = "llvm.extractvalue"(%p5) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o5 = "llvm.extractvalue"(%p5) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    %p6 = "llvm.intr.sadd.with.overflow"(%c, %d) : (i8, i8) -> !llvm.struct<(i8, i1)>
    %v6 = "llvm.extractvalue"(%p6) <{position = array<i64: 0>}> : (!llvm.struct<(i8, i1)>) -> i8
    %o6 = "llvm.extractvalue"(%p6) <{position = array<i64: 1>}> : (!llvm.struct<(i8, i1)>) -> i1
    "func.return"(%v0, %o0, %v1, %o1, %v2, %o2, %v3, %o3, %v4, %o4, %v5, %o5, %v6, %o6)
      : (i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1, i8, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[{{(poison, ){11}poison}}, 0x7f#8, 0x0#1]
