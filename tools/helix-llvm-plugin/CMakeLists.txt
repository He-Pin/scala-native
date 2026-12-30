# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors

cmake_minimum_required(VERSION 3.16)
project(HelixLlvmPlugins LANGUAGES C CXX)

find_package(LLVM REQUIRED CONFIG)

message(STATUS "Found LLVM ${LLVM_PACKAGE_VERSION}")
message(STATUS "Using LLVMConfig.cmake in: ${LLVM_DIR}")

if(LLVM_VERSION_MAJOR LESS 16 OR LLVM_VERSION_MAJOR GREATER 23)
  message(WARNING
    "Helix LLVM plugins are targeting LLVM 16-23; detected LLVM ${LLVM_VERSION_MAJOR}.")
endif()

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_POSITION_INDEPENDENT_CODE ON)

include_directories(SYSTEM ${LLVM_INCLUDE_DIRS})
separate_arguments(LLVM_DEFINITIONS_LIST NATIVE_COMMAND ${LLVM_DEFINITIONS})
add_definitions(${LLVM_DEFINITIONS_LIST})

function(add_helix_llvm_plugin target_name source_file)
  add_library(${target_name} MODULE ${source_file})
  target_compile_options(${target_name} PRIVATE -fno-exceptions)
  if(NOT LLVM_ENABLE_RTTI)
    target_compile_options(${target_name} PRIVATE -fno-rtti)
  endif()
  if(APPLE)
    set_target_properties(${target_name} PROPERTIES
      SUFFIX ".dylib"
    )
    target_link_options(${target_name} PRIVATE -undefined dynamic_lookup)
  else()
    set_target_properties(${target_name} PROPERTIES
      SUFFIX ".so"
    )
  endif()
endfunction()

# Correctness pass plugin (GC_HELIX_POST_OPT_SP=1).
add_helix_llvm_plugin(HelixStatepointPlugin HelixStatepointPlugin.cpp)

# Standalone optional optimization pass plugin (strictly separate from correctness).
add_helix_llvm_plugin(HelixOptimizer HelixOptimizer.cpp)

# The statepoint plugin as a program, for a clang that loads no plugin (Windows).
llvm_map_components_to_libnames(HELIX_LLVM_LIBS all)
add_executable(helix-standalone HelixStandalone.cpp)
target_compile_options(helix-standalone PRIVATE -fno-exceptions)
if(NOT LLVM_ENABLE_RTTI)
  target_compile_options(helix-standalone PRIVATE -fno-rtti)
endif()
if(LLVM_LINK_LLVM_DYLIB)
  target_link_libraries(helix-standalone PRIVATE LLVM)
else()
  target_link_libraries(helix-standalone PRIVATE ${HELIX_LLVM_LIBS})
endif()
