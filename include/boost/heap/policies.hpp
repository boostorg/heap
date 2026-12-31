// boost heap
//
// Copyright (C) 2010-2011 Tim Blechmann
//
// Distributed under the Boost Software License, Version 1.0. (See
// accompanying file LICENSE_1_0.txt or copy at
// http://www.boost.org/LICENSE_1_0.txt)

#ifndef BOOST_HEAP_POLICIES_HPP
#define BOOST_HEAP_POLICIES_HPP

#include <boost/concept_check.hpp>

#include <type_traits>

#ifdef BOOST_HAS_PRAGMA_ONCE
#    pragma once
#endif

namespace boost { namespace heap {

/** \brief Specifies the predicate for the heap order
 */
template < typename T >
struct compare
{};

/** \brief Configure heap as mutable
 *
 *  Certain heaps need to be configured specifically do be mutable.
 *
 * */
template < bool T >
struct mutable_
{};

/** \brief Specifies allocator for the internal memory management
 */
template < typename T >
struct allocator
{};

/** \brief Configure a heap as \b stable
 *
 * A priority queue is stable, if elements with the same priority are popped from the heap, in the same order as
 * they are inserted.
 * */
template < bool T >
struct stable
{};

/** \brief Specifies the type for stability counter
 *
 * */
template < typename IntType >
struct stability_counter_type
{};

/** \brief Configures complexity of <tt> size() </tt>
 *
 * Specifies, whether size() should have linear or constant complexity.
 * */
template < bool T >
struct constant_time_size
{};

/** \brief Store parent pointer in heap node.
 *
 * Maintaining a parent pointer adds some maintenance and size overhead, but iterating a heap is more efficient.
 * */
template < bool T >
struct store_parent_pointer
{};

/** \brief Specify arity.
 *
 * Specifies the arity of a D-ary heap
 * */
template < unsigned int T >
struct arity
{};

namespace detail {

template < class... Options >
struct options
{};

template < template < bool > class Policy, bool Default, class Options >
struct bool_option : std::integral_constant< bool, Default >
{};

template < template < bool > class Policy, bool Default, bool Value, class... Rest >
struct bool_option< Policy, Default, options< Policy< Value >, Rest... > > : std::integral_constant< bool, Value >
{};

template < template < bool > class Policy, bool Default, class Other, class... Rest >
struct bool_option< Policy, Default, options< Other, Rest... > > : bool_option< Policy, Default, options< Rest... > >
{};

template < template < class > class Policy, class Default, class Options >
struct type_option
{
    typedef Default type;
};

template < template < class > class Policy, class Default, class T, class... Rest >
struct type_option< Policy, Default, options< Policy< T >, Rest... > >
{
    typedef T type;
};

template < template < class > class Policy, class Default, class Other, class... Rest >
struct type_option< Policy, Default, options< Other, Rest... > > : type_option< Policy, Default, options< Rest... > >
{};

template < template < unsigned int > class Policy, class Options >
struct uint_option;

template < template < unsigned int > class Policy, unsigned int Value, class... Rest >
struct uint_option< Policy, options< Policy< Value >, Rest... > > : std::integral_constant< unsigned int, Value >
{};

template < template < unsigned int > class Policy, class Other, class... Rest >
struct uint_option< Policy, options< Other, Rest... > > : uint_option< Policy, options< Rest... > >
{};

template < typename bound_args >
struct extract_stable : bool_option< ::boost::heap::stable, false, bound_args >
{};

template < typename bound_args >
struct extract_mutable : bool_option< ::boost::heap::mutable_, false, bound_args >
{};

} // namespace detail

}} // namespace boost::heap

#endif /* BOOST_HEAP_POLICIES_HPP */
