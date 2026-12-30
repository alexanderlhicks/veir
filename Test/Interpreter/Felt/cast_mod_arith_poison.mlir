// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// A field element has no poison: a cast of a poison integer to a field is undefined behavior.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !felt.type<"babybear">}> ({
    %p = "llvm.mlir.poison"() : () -> i32
    %f = "builtin.unrealized_conversion_cast"(%p) : (i32) -> !felt.type<"babybear">
    "func.return"(%f) : (!felt.type<"babybear">) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior
