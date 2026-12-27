/*=============================================================================
    Copyright (c) 2010 Tim Blechmann

    Use, modification and distribution is subject to the Boost Software
    License, Version 1.0. (See accompanying file LICENSE_1_0.txt or copy at
    http://www.boost.org/LICENSE_1_0.txt)
=============================================================================*/

#define BOOST_TEST_MAIN
#include <boost/test/unit_test.hpp>

#if !defined( NDEBUG ) && !defined( BOOST_DISABLE_ASSERTS ) && !defined( BOOST_HEAP_SANITYCHECKS )
#    define BOOST_HEAP_SANITYCHECKS
#endif
#include <boost/heap/binomial_heap.hpp>

#include "common_heap_tests.hpp"
#include "merge_heap_tests.hpp"
#include "mutable_heap_tests.hpp"
#include "stable_heap_tests.hpp"

template < bool stable, bool constant_time_size >
void run_binomial_heap_test( void )
{
    typedef boost::heap::binomial_heap< int,
                                        boost::heap::stable< stable >,
                                        boost::heap::compare< std::less< int > >,
                                        boost::heap::allocator< std::allocator< int > >,
                                        boost::heap::constant_time_size< constant_time_size > >
        pri_queue;

    BOOST_CONCEPT_ASSERT( (boost::heap::MutablePriorityQueue< pri_queue >));
    BOOST_CONCEPT_ASSERT( (boost::heap::MergablePriorityQueue< pri_queue >));

    run_common_heap_tests< pri_queue >();
    run_iterator_heap_tests< pri_queue >();
    run_copyable_heap_tests< pri_queue >();
    run_moveable_heap_tests< pri_queue >();

    run_merge_tests< pri_queue >();

    run_mutable_heap_tests< pri_queue >();
    run_ordered_iterator_tests< pri_queue >();

    if ( stable ) {
        typedef boost::heap::binomial_heap< q_tester,
                                            boost::heap::stable< stable >,
                                            boost::heap::constant_time_size< constant_time_size > >
            stable_pri_queue;

        run_stable_heap_tests< stable_pri_queue >();
    }

    typedef boost::heap::binomial_heap< int,
                                        boost::heap::stable< stable >,
                                        boost::heap::compare< std::less< int > >,
                                        boost::heap::allocator< boost::container::pmr::polymorphic_allocator< int > >,
                                        boost::heap::constant_time_size< constant_time_size > >
        pmr_pri_queue;

    pri_queue_test_stateful_allocator< pmr_pri_queue >();
}

BOOST_AUTO_TEST_CASE( binomial_heap_test )
{
    run_binomial_heap_test< false, false >();
    run_binomial_heap_test< false, true >();
    run_binomial_heap_test< true, false >();
    run_binomial_heap_test< true, true >();

    RUN_EMPLACE_TEST( binomial_heap );
}

BOOST_AUTO_TEST_CASE( binomial_heap_compare_lookup_test )
{
    typedef boost::heap::
        binomial_heap< int, boost::heap::compare< less_with_T >, boost::heap::allocator< std::allocator< int > > >
            pri_queue;
    run_common_heap_tests< pri_queue >();
}

BOOST_AUTO_TEST_CASE( binomial_heap_leak_test )
{
    typedef boost::heap::binomial_heap< std::shared_ptr< int > > pri_queue;
    run_leak_check_test< pri_queue >();
}

BOOST_AUTO_TEST_CASE( binomial_heap_edge_cases )
{
    typedef boost::heap::binomial_heap< int > pri_queue;
    run_common_edge_case_tests< pri_queue >();
    run_ordered_iterator_edge_case_tests< pri_queue >();
    run_merge_edge_case_tests< pri_queue >();
    run_mutable_heap_edge_case_tests< pri_queue >();
}

BOOST_AUTO_TEST_CASE( binomial_heap_stable_edge_cases )
{
    typedef boost::heap::binomial_heap< q_tester, boost::heap::stable< true > > stable_queue;
    run_stable_heap_edge_case_tests< stable_queue >();
}

BOOST_AUTO_TEST_CASE( binomial_heap_equivalent_maxima )
{
    boost::heap::binomial_heap< int > q;
    q.push( 100 );
    q.push( 100 );
    BOOST_REQUIRE_EQUAL( std::distance( q.ordered_begin(), q.ordered_end() ), 2 );
    q.emplace( 100 );
    q.emplace( 100 );
    BOOST_REQUIRE_EQUAL( std::distance( q.ordered_begin(), q.ordered_end() ), 4 );
}

BOOST_AUTO_TEST_CASE( binomial_heap_merge_remaining_roots )
{
    boost::heap::binomial_heap< int > q, r;
    q.push( 0 );
    for ( int i = 6; i > 0; --i )
        r.push( i );

    q.merge( r );
    BOOST_REQUIRE_EQUAL( q.top(), 6 );
    check_q( q, make_test_data( 7 ) );
}

BOOST_AUTO_TEST_CASE( binomial_heap_merge_carry_before_equal_degrees )
{
    // Both forests have degrees 0 and 2. The carry of degree 1
    // must leave both degree-2 roots available for linking.
    boost::heap::binomial_heap< int > q, r;
    fill_q( q, make_test_data( 5 ) );
    fill_q( r, make_test_data( 5, 5 ) );
    q.merge( r );
    check_q( q, make_test_data( 10 ) );
}
