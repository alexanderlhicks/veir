// RUN: veir-opt %s -p=canonicalize | filecheck %s
// RUN: veir-opt %s -p='canonicalize{unique-constants=false}' | filecheck %s --check-prefix=OFF

// `unique-constants` replaces two `llvm.mlir.poison` operations at the same
// LLVM struct or array type by one, and keeps those at different types apart.
// SCCP replaces a block argument whose value is the poison value of such a type
// by `llvm.mlir.poison`, which `unique-constants` merges with the operation that
// defines the value passed to the block.

"builtin.module"() ({
  "func.func"() <{function_type = () -> (), sym_name = "same_type"}> ({
    %s_a = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
    %s_b = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
    %a_a = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
    %a_b = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
    "test.test"(%s_a) : (!llvm.struct<(i32, i1)>) -> ()
    "test.test"(%s_b) : (!llvm.struct<(i32, i1)>) -> ()
    "test.test"(%a_a) : (!llvm.array<2 x i8>) -> ()
    "test.test"(%a_b) : (!llvm.array<2 x i8>) -> ()
    "func.return"() : () -> ()
  }) : () -> ()

  // CHECK-LABEL: func.func @same_type
  // CHECK-NEXT:  %[[S:.*]] = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
  // CHECK-NEXT:  %[[A:.*]] = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
  // CHECK-NEXT:  "test.test"(%[[S]]) : (!llvm.struct<(i32, i1)>) -> ()
  // CHECK-NEXT:  "test.test"(%[[S]]) : (!llvm.struct<(i32, i1)>) -> ()
  // CHECK-NEXT:  "test.test"(%[[A]]) : (!llvm.array<2 x i8>) -> ()
  // CHECK-NEXT:  "test.test"(%[[A]]) : (!llvm.array<2 x i8>) -> ()
  // CHECK-NEXT:  "func.return"() : () -> ()

  // OFF-LABEL:   func.func @same_type
  // OFF-NEXT:    %[[S_A:.*]] = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
  // OFF-NEXT:    %[[S_B:.*]] = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
  // OFF-NEXT:    %[[A_A:.*]] = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
  // OFF-NEXT:    %[[A_B:.*]] = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
  // OFF-NEXT:    "test.test"(%[[S_A]])
  // OFF-NEXT:    "test.test"(%[[S_B]])
  // OFF-NEXT:    "test.test"(%[[A_A]])
  // OFF-NEXT:    "test.test"(%[[A_B]])

  // `llvm.mlir.poison` at different types stays separate. The packed and the
  // unpacked struct of `i32` and `i1` have the same poison value, and their
  // types differ.
  "func.func"() <{function_type = () -> (), sym_name = "distinct"}> ({
    %a = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
    %b = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i32)>
    %c = "llvm.mlir.poison"() : () -> !llvm.struct<packed (i32, i1)>
    %d = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
    "test.test"(%a) : (!llvm.struct<(i32, i1)>) -> ()
    "test.test"(%b) : (!llvm.struct<(i32, i32)>) -> ()
    "test.test"(%c) : (!llvm.struct<packed (i32, i1)>) -> ()
    "test.test"(%d) : (!llvm.array<2 x i8>) -> ()
    "func.return"() : () -> ()
  }) : () -> ()

  // CHECK-LABEL: func.func @distinct
  // CHECK-NEXT:  %[[DA:.*]] = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
  // CHECK-NEXT:  %[[DB:.*]] = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i32)>
  // CHECK-NEXT:  %[[DC:.*]] = "llvm.mlir.poison"() : () -> !llvm.struct<packed (i32, i1)>
  // CHECK-NEXT:  %[[DD:.*]] = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
  // CHECK-NEXT:  "test.test"(%[[DA]]) : (!llvm.struct<(i32, i1)>) -> ()
  // CHECK-NEXT:  "test.test"(%[[DB]]) : (!llvm.struct<(i32, i32)>) -> ()
  // CHECK-NEXT:  "test.test"(%[[DC]]) : (!llvm.struct<packed (i32, i1)>) -> ()
  // CHECK-NEXT:  "test.test"(%[[DD]]) : (!llvm.array<2 x i8>) -> ()
  // CHECK-NEXT:  "func.return"() : () -> ()

  "func.func"() <{function_type = () -> (), sym_name = "block_argument"}> ({
    %s = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
    %a = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
    "cf.br"(%s, %a) [^next] : (!llvm.struct<(i32, i1)>, !llvm.array<2 x i8>) -> ()
  ^next(%s_arg : !llvm.struct<(i32, i1)>, %a_arg : !llvm.array<2 x i8>):
    "test.test"(%s_arg) : (!llvm.struct<(i32, i1)>) -> ()
    "test.test"(%a_arg) : (!llvm.array<2 x i8>) -> ()
    "func.return"() : () -> ()
  }) : () -> ()

  // CHECK-LABEL: func.func @block_argument
  // CHECK-NEXT:  %[[BS:.*]] = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, i1)>
  // CHECK-NEXT:  %[[BA:.*]] = "llvm.mlir.poison"() : () -> !llvm.array<2 x i8>
  // CHECK-NEXT:  "cf.br"(%[[BS]], %[[BA]]) [^[[NEXT:[0-9]+]]]
  // CHECK-NEXT:  ^[[NEXT]](
  // CHECK-NEXT:    "test.test"(%[[BS]]) : (!llvm.struct<(i32, i1)>) -> ()
  // CHECK-NEXT:    "test.test"(%[[BA]]) : (!llvm.array<2 x i8>) -> ()
  // CHECK-NEXT:    "func.return"() : () -> ()
}) : () -> ()
