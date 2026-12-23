// RUN: not veir-interpret %s 2>&1 | filecheck %s
// RUN: CTREE_FAIL_CHECK
// NO_CROSS_CHECK: LLVM gives the struct a poison value, and VeIR has no vector value

// A vector has no poison value in the interpreter, so a struct with a vector
// member has none either and `llvm.mlir.poison` fails to interpret.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !llvm.struct<(i32, vector<2xi32>)>}> ({
    %s = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, vector<2xi32>)>
    "func.return"(%s) : (!llvm.struct<(i32, vector<2xi32>)>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      poison_aggregate_no_poison_value.mlir:10:5: error: failed to interpret operation
// CHECK-NEXT:     %s = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, vector<2xi32>)>
// CHECK-NEXT:     ^
// CTREE: error: failed to interpret module
